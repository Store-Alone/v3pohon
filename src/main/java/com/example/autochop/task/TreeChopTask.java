package com.example.autochop.task;

import com.example.autochop.AreaSelection;
import com.example.autochop.AutoChopConfig;
import com.example.autochop.AutoChopStats;
import com.example.autochop.path.NavGrid;
import com.example.autochop.path.Walker;
import com.example.autochop.tree.Tree;
import com.example.autochop.tree.TreeScanner;
import com.example.autochop.util.BlockBreaker;
import com.example.autochop.util.InputHelper;
import com.example.autochop.util.InventoryHelper;
import com.example.autochop.util.SmoothCamera;
import net.minecraft.block.Block;
import net.minecraft.block.BlockState;
import net.minecraft.client.MinecraftClient;
import net.minecraft.client.network.ClientPlayerEntity;
import net.minecraft.client.world.ClientWorld;
import net.minecraft.entity.ItemEntity;
import net.minecraft.item.Item;
import net.minecraft.item.ItemStack;
import net.minecraft.item.Items;
import net.minecraft.registry.Registries;
import net.minecraft.registry.tag.BlockTags;
import net.minecraft.registry.tag.ItemTags;
import net.minecraft.util.Hand;
import net.minecraft.util.Identifier;
import net.minecraft.util.hit.BlockHitResult;
import net.minecraft.util.hit.HitResult;
import net.minecraft.util.math.BlockPos;
import net.minecraft.util.math.Box;
import net.minecraft.util.math.Direction;
import net.minecraft.util.math.Vec3d;
import net.minecraft.world.RaycastContext;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.Iterator;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Supplier;

/**
 * State machine: CARI_POHON -> TEBANG -> AMBIL_DROP -> TANAM_SAPLING -> CARI_POHON.
 * TEBANG = jalan + menebang sekaligus: tombol serang ditahan terus selama ada batang yang
 * terjangkau, badan tetap bergerak ke posisi berikutnya. Jalur diutamakan yang tidak merusak daun.
 * CARI_POHON = tidak menebang, hanya menunggu/mencari pohon berikutnya.
 */
public final class TreeChopTask implements Task {
    private enum State {
        CARI_POHON("Cari pohon"),
        TEBANG("Menebang"),
        AMBIL_DROP("Ambil drop"),
        TANAM_SAPLING("Menanam"),
        SELESAI("Selesai");

        final String label;

        State(String label) { this.label = label; }
    }

    private static final int MAX_CONSECUTIVE_FAILURES = 8;
    private static final int MAX_REWALKS = 12;
    private static final int SCAN_BUDGET = 120000;
    private static final long MAX_SCAN_BLOCKS = 30_000_000L;

    private final Supplier<AreaSelection> areaSupplier;
    private final boolean planRoute;
    private final Walker walker = new Walker();
    private final Map<Long, Long> blacklist = new HashMap<>();
    private final List<BlockPos> candidates = new ArrayList<>();
    private final Set<Integer> ignoredDrops = new HashSet<>();
    private final Set<Long> skippedLogs = new HashSet<>();
    private final Set<Long> treeLogs = new HashSet<>();
    private final BlockPos.Mutable scanPos = new BlockPos.Mutable();

    private State state = State.CARI_POHON;
    private int stateTicks;
    private long age;
    private int consecutiveFailures;
    private String endReason;

    // scan
    private boolean scanning;
    private long scanIndex;
    private long scanTotal;
    private int scanMinX, scanMinY, scanMinZ, scanSX, scanSY, scanSZ;
    private int scanCooldown;

    // pohon
    private Tree tree;
    private BlockPos targetLog;
    private int rewalks;

    // menebang sambil jalan
    private boolean chopWalking;
    private boolean justArrived;
    private boolean allowLeaf;
    private BlockPos lastWork;
    private Block lastWorkBlock;
    private boolean lastWorkWasLog;
    private int workTicks;
    private int idleTicks;

    // drop
    private ItemEntity dropTarget;
    private Vec3d dropAnchor = Vec3d.ZERO;
    private int dropTicks;
    private int arrivedTicks;

    // tanam
    private boolean plantWalking;
    private int placeAttempts;
    private int placeCooldown;

    /**
     * planRoute = true (mode area terkunci): area dipindai sekali, urutan pohon disusun sekali
     * (rute terdekat berantai dari posisi awal), lalu ditebang berurutan sampai habis.
     * Scan ulang hanya terjadi saat rute habis, untuk memastikan area benar-benar bersih.
     */
    public TreeChopTask(Supplier<AreaSelection> areaSupplier, boolean planRoute) {
        this.areaSupplier = areaSupplier;
        this.planRoute = planRoute;
    }

    // ---------------------------------------------------------------- Task

    @Override
    public String name() { return state.label; }

    @Override
    public void start(MinecraftClient mc) {
        age = 0;
        consecutiveFailures = 0;
        endReason = null;
        tree = null;
        targetLog = null;
        blacklist.clear();
        candidates.clear();
        enter(State.CARI_POHON);
    }

    @Override
    public void stop(MinecraftClient mc) {
        walker.stop(mc);
        InputHelper.releaseAll(mc);
    }

    @Override
    public boolean isDone() { return state == State.SELESAI; }

    @Override
    public String endReason() { return endReason; }

    @Override
    public void tick(MinecraftClient mc) {
        if (state == State.SELESAI) return;
        age++;
        stateTicks++;
        if (stateTicks > timeoutFor(state)) {
            onTimeout(mc);
            return;
        }
        switch (state) {
            case CARI_POHON -> tickSearch(mc);
            case TEBANG -> tickChop(mc);
            case AMBIL_DROP -> tickDrops(mc);
            case TANAM_SAPLING -> tickPlant(mc);
            default -> { }
        }
    }

    // ---------------------------------------------------------------- helper state

    private void enter(State s) {
        state = s;
        stateTicks = 0;
        switch (s) {
            case CARI_POHON -> {
                scanning = false;
                scanCooldown = AutoChopConfig.productive ? 0 : 20;
            }
            case TEBANG -> {
                chopWalking = false;
                justArrived = false;
                allowLeaf = false;
                lastWork = null;
                workTicks = 0;
                idleTicks = 0;
            }
            case AMBIL_DROP -> {
                dropTarget = null;
                dropTicks = 0;
                arrivedTicks = 0;
            }
            case TANAM_SAPLING -> {
                plantWalking = false;
                placeAttempts = 0;
                placeCooldown = 0;
            }
            default -> { }
        }
    }

    private int timeoutFor(State s) {
        return switch (s) {
            case CARI_POHON -> 6000;
            case TEBANG -> 4000;
            case AMBIL_DROP -> 1500;
            case TANAM_SAPLING -> 500;
            default -> Integer.MAX_VALUE;
        };
    }

    private void onTimeout(MinecraftClient mc) {
        walker.stop(mc);
        BlockBreaker.release(mc);
        fail();
        if (state == State.SELESAI) return;
        switch (state) {
            case CARI_POHON -> finish("Timeout saat mencari pohon");
            case TEBANG -> {
                leaveChop(mc);
                enter(State.AMBIL_DROP);
            }
            case AMBIL_DROP -> enter(State.TANAM_SAPLING);
            case TANAM_SAPLING -> finishTree();
            default -> { }
        }
    }

    private void fail() {
        if (++consecutiveFailures >= MAX_CONSECUTIVE_FAILURES) {
            finish("Terlalu banyak kegagalan beruntun");
        }
    }

    private void success() {
        consecutiveFailures = 0;
    }

    private void finish(String reason) {
        endReason = reason;
        state = State.SELESAI;
    }

    private void finishTree() {
        if (tree != null) AutoChopStats.trees++;
        tree = null;
        targetLog = null;
        skippedLogs.clear();
        treeLogs.clear();
        ignoredDrops.clear();
        enter(State.CARI_POHON);
    }

    // ---------------------------------------------------------------- blacklist

    private void blacklist(BlockPos p) {
        blacklist.put(p.asLong(), age + AutoChopConfig.blacklistTicks);
    }

    private boolean isBlacklisted(BlockPos p) {
        Long expire = blacklist.get(p.asLong());
        if (expire == null) return false;
        if (expire < age) {
            blacklist.remove(p.asLong());
            return false;
        }
        return true;
    }

    // ---------------------------------------------------------------- CARI_POHON

    private boolean beginScan() {
        AreaSelection area = areaSupplier.get();
        scanMinX = area.minX();
        scanMinY = area.minY();
        scanMinZ = area.minZ();
        scanSX = area.maxX() - area.minX() + 1;
        scanSY = area.maxY() - area.minY() + 1;
        scanSZ = area.maxZ() - area.minZ() + 1;
        scanTotal = (long) scanSX * scanSY * scanSZ;
        if (scanTotal > MAX_SCAN_BLOCKS) {
            finish("Area terlalu besar, kecilkan radius");
            return false;
        }
        scanIndex = 0;
        candidates.clear();
        scanning = true;
        return true;
    }

    private void scanSome(ClientWorld w) {
        int budget = SCAN_BUDGET;
        while (budget-- > 0 && scanIndex < scanTotal) {
            long i = scanIndex++;
            int y = (int) (i % scanSY);
            i /= scanSY;
            int z = (int) (i % scanSZ);
            int x = (int) (i / scanSZ);
            scanPos.set(scanMinX + x, scanMinY + y, scanMinZ + z);
            if (w.getBlockState(scanPos).isIn(BlockTags.LOGS) && isBaseLog(w, scanPos)) {
                candidates.add(scanPos.toImmutable());
            }
        }
    }

    /** Susun urutan kunjungan sekali: tetangga terdekat berantai (zigzag per baris kalau terlalu banyak). */
    private void orderRoute(BlockPos start) {
        List<BlockPos> left = new ArrayList<>(candidates);
        candidates.clear();
        if (left.size() > 3000) {
            left.sort((a, b) -> {
                int ra = Math.floorDiv(a.getZ(), 16);
                int rb = Math.floorDiv(b.getZ(), 16);
                if (ra != rb) return Integer.compare(ra, rb);
                return (ra & 1) == 0 ? Integer.compare(a.getX(), b.getX()) : Integer.compare(b.getX(), a.getX());
            });
            candidates.addAll(left);
            return;
        }
        BlockPos cur = start;
        while (!left.isEmpty()) {
            int bi = 0;
            double bd = Double.MAX_VALUE;
            for (int i = 0; i < left.size(); i++) {
                BlockPos c = left.get(i);
                double dx = c.getX() - cur.getX();
                double dz = c.getZ() - cur.getZ();
                double d = dx * dx + dz * dz;
                if (d < bd) {
                    bd = d;
                    bi = i;
                }
            }
            cur = left.remove(bi);
            candidates.add(cur);
        }
    }

    private boolean isBaseLog(ClientWorld w, BlockPos pos) {
        if (!w.getBlockState(pos).isIn(BlockTags.LOGS)) return false;
        BlockState below = w.getBlockState(pos.down());
        if (below.isIn(BlockTags.LOGS) || !below.isIn(BlockTags.DIRT)) return false;
        return !isBlacklisted(pos);
    }

    /** Kandidat valid terdekat dari pemain; yang sudah tidak valid dibuang. */
    private BlockPos takeNearest(ClientWorld w, ClientPlayerEntity p) {
        BlockPos here = p.getBlockPos();
        AreaSelection area = areaSupplier.get();
        if (planRoute) {
            // ikuti rute yang sudah direncanakan: ambil yang berikutnya yang masih valid
            while (!candidates.isEmpty()) {
                BlockPos c = candidates.remove(0);
                if (isBaseLog(w, c) && area.contains(c)) return c;
            }
            return null;
        }
        BlockPos best = null;
        double bestD = Double.MAX_VALUE;
        Iterator<BlockPos> it = candidates.iterator();
        while (it.hasNext()) {
            BlockPos c = it.next();
            if (!isBaseLog(w, c) || !area.contains(c)) {
                it.remove();
                continue;
            }
            double d = c.getSquaredDistance(here);
            if (d < bestD) {
                bestD = d;
                best = c;
            }
        }
        if (best != null) candidates.remove(best);
        return best;
    }

    private void tickSearch(MinecraftClient mc) {
        // mencari pohon = tidak menebang, tunggu sampai ada pohon yang mau ditebang
        InputHelper.releaseMovement(mc);
        BlockBreaker.release(mc);
        ClientWorld w = mc.world;
        ClientPlayerEntity p = mc.player;

        if (scanCooldown > 0) {
            scanCooldown--;
            return;
        }

        if (scanning) {
            scanSome(w);
            if (scanIndex >= scanTotal) {
                scanning = false;
                if (candidates.isEmpty()) {
                    finish("Area bersih: tidak ada pohon tersisa (hanya chunk yang termuat)");
                } else if (planRoute) {
                    orderRoute(p.getBlockPos());
                }
            }
            return;
        }

        if (candidates.isEmpty()) {
            beginScan(); // daftar habis: scan ulang (kalau hasilnya kosong -> selesai)
            return;
        }

        int tries = 0;
        while (tries++ < 4) {
            BlockPos c = takeNearest(w, p);
            if (c == null) return; // daftar habis, tick depan scan ulang
            Tree t = TreeScanner.scan(w, c, AutoChopConfig.maxTreeLogs);
            if (t == null) {
                blacklist(c);
                continue;
            }
            tree = t;
            treeLogs.clear();
            for (BlockPos l : t.logs) treeLogs.add(l.asLong());
            candidates.removeIf(b -> treeLogs.contains(b.asLong()));
            skippedLogs.clear();
            rewalks = 0;
            targetLog = nextLog(w);
            if (targetLog == null) {
                tree = null;
                continue;
            }
            enter(State.TEBANG);
            return;
        }
    }

    // ---------------------------------------------------------------- JALAN (helper)

    private boolean inReach(ClientPlayerEntity p, BlockPos pos) {
        return p.getEyePos().distanceTo(pos.toCenterPos()) <= p.getBlockInteractionRange() - 0.3;
    }

    /** True kalau dari titik mata eye tidak ada block lain di antara mata dan target. */
    private boolean clearFrom(ClientWorld w, ClientPlayerEntity p, Vec3d eye, BlockPos target) {
        BlockHitResult hit = w.raycast(new RaycastContext(eye, target.toCenterPos(),
                RaycastContext.ShapeType.OUTLINE, RaycastContext.FluidHandling.NONE, p));
        return hit.getType() != HitResult.Type.BLOCK || hit.getBlockPos().equals(target);
    }

    private Set<Long> computeGoals(ClientWorld w, ClientPlayerEntity p, BlockPos target,
                                   boolean avoidColumn, boolean needLos) {
        NavGrid grid = new NavGrid(w);
        Set<Long> goals = new HashSet<>();
        double reach = p.getBlockInteractionRange();
        Vec3d center = target.toCenterPos();
        int r = (int) Math.ceil(reach) + 1;
        for (int dx = -r; dx <= r; dx++) {
            for (int dy = -r - 2; dy <= r; dy++) {
                for (int dz = -r; dz <= r; dz++) {
                    BlockPos c = target.add(dx, dy, dz);
                    if (c.equals(target)) continue;
                    if (avoidColumn && c.getX() == target.getX() && c.getZ() == target.getZ()) continue;
                    Vec3d eye = new Vec3d(c.getX() + 0.5, c.getY() + 1.62, c.getZ() + 0.5);
                    if (eye.distanceTo(center) > reach - 0.5) continue;
                    if (!grid.valid(c)) continue;
                    // posisi yang pandangannya ke batang bersih (tanpa daun) lebih disukai
                    if (needLos && !clearFrom(w, p, eye, target)) continue;
                    goals.add(c.asLong());
                }
            }
        }
        return goals;
    }

    /** Target jalan = block kosong dekat batang yang dari situ target dalam jangkauan (bukan pusat log). */
    private void startWalkTo(MinecraftClient mc, BlockPos target, boolean avoidColumn, boolean needLos) {
        ClientPlayerEntity p = mc.player;
        Set<Long> goals = needLos ? computeGoals(mc.world, p, target, avoidColumn, true) : new HashSet<>();
        if (goals.isEmpty()) {
            goals = computeGoals(mc.world, p, target, avoidColumn, false); // tidak ada yang bersih: terpaksa
        }
        walker.begin(goals, target.toCenterPos(), p.getBlockInteractionRange() + 2.0);
    }

    private void onWalkFail(MinecraftClient mc) {
        walker.stop(mc);
        BlockBreaker.release(mc);
        if (tree != null && tree.chopped == 0) {
            blacklist(tree.base); // pohon tak terjangkau: blacklist sementara
            tree = null;
            targetLog = null;
            treeLogs.clear();
            enter(State.CARI_POHON);
        } else {
            // bagian atas tak terjangkau: lewati sisa pohon
            enter(State.AMBIL_DROP);
        }
    }

    // ---------------------------------------------------------------- TEBANG

    private boolean isLog(ClientWorld w, BlockPos p) {
        return w.getBlockState(p).isIn(BlockTags.LOGS);
    }

    private BlockPos nextLog(ClientWorld w) {
        for (BlockPos l : tree.logs) {
            if (skippedLogs.contains(l.asLong())) continue;
            if (isLog(w, l)) return l;
        }
        return null;
    }

    private boolean ensureAxe(MinecraftClient mc, ClientPlayerEntity p) {
        if (InventoryHelper.isUsableAxe(p.getMainHandStack())) return true;
        int slot = InventoryHelper.findBestAxeSlot(p.getInventory());
        if (slot >= 0) {
            InventoryHelper.moveToHotbar(mc, p, slot);
        }
        return false; // dicek lagi tick berikutnya
    }

    private void skipLog() {
        if (targetLog != null) skippedLogs.add(targetLog.asLong());
        targetLog = null;
        lastWork = null;
        workTicks = 0;
        idleTicks = 0;
        allowLeaf = false;
        chopWalking = false;
    }

    /** Berhenti menebang/jalan (tombol dilepas). */
    private void leaveChop(MinecraftClient mc) {
        walker.stop(mc);
        BlockBreaker.release(mc);
        chopWalking = false;
        lastWork = null;
    }

    private boolean lineClear(ClientWorld w, ClientPlayerEntity p, BlockPos target) {
        return clearFrom(w, p, p.getEyePos(), target);
    }

    /**
     * Block yang dipukul tick ini: batang target kalau terjangkau dan bersih; kalau tidak, batang lain
     * milik pohon ini yang terjangkau dan bersih (jadi menebang tetap jalan walau sedang mendekat).
     * Daun hanya dipukul sebagai jalan terakhir (allowLeaf), setelah pindah posisi tidak membantu.
     */
    private BlockPos resolveWork(ClientWorld w, ClientPlayerEntity p) {
        BlockPos leafBlocker = null;
        if (inReach(p, targetLog)) {
            BlockHitResult hit = w.raycast(new RaycastContext(p.getEyePos(), targetLog.toCenterPos(),
                    RaycastContext.ShapeType.OUTLINE, RaycastContext.FluidHandling.NONE, p));
            if (hit.getType() != HitResult.Type.BLOCK || hit.getBlockPos().equals(targetLog)) {
                return targetLog;
            }
            BlockPos hp = hit.getBlockPos();
            BlockState hs = w.getBlockState(hp);
            if (hs.isIn(BlockTags.LOGS) && treeLogs.contains(hp.asLong())) {
                return hp; // batang lain milik pohon ini menghalangi: tebang dulu
            }
            if (hs.isIn(BlockTags.LEAVES)) {
                leafBlocker = hp;
            } else if (hs.getCollisionShape(w, hp).isEmpty()) {
                return hp; // rumput/tanaman menghalangi: tebas
            }
        }
        int checked = 0;
        for (BlockPos l : tree.logs) { // urut bawah -> atas
            if (checked >= 16) break;
            if (l.equals(targetLog) || !isLog(w, l) || !inReach(p, l)) continue;
            checked++;
            if (lineClear(w, p, l)) return l;
        }
        if (leafBlocker != null && allowLeaf && AutoChopConfig.breakLeaves) return leafBlocker;
        return null;
    }

    private void tickChop(MinecraftClient mc) {
        ClientPlayerEntity p = mc.player;
        ClientWorld w = mc.world;
        if (tree == null) {
            leaveChop(mc);
            enter(State.CARI_POHON);
            return;
        }

        // block yang tadi dipukul sudah hancur?
        if (lastWork != null && w.getBlockState(lastWork).getBlock() != lastWorkBlock) {
            if (lastWorkWasLog) {
                tree.chopped++;
                AutoChopStats.logs++;
                success();
            }
            lastWork = null;
            workTicks = 0;
            idleTicks = 0;
        }

        // target = batang paling bawah yang masih ada (bawah -> atas, sisanya melayang)
        if (targetLog == null || !isLog(w, targetLog)) {
            targetLog = nextLog(w);
            allowLeaf = false;
            chopWalking = false;
            if (targetLog == null) {
                leaveChop(mc);
                enter(State.AMBIL_DROP);
                return;
            }
        }

        if (!ensureAxe(mc, p)) {
            InputHelper.releaseMovement(mc);
            BlockBreaker.release(mc);
            return;
        }

        BlockPos work = resolveWork(w, p);
        boolean workIsLog = work != null && isLog(w, work);
        boolean targetClear = work != null && work.equals(targetLog);
        // diam hanya kalau batang target sudah bisa dipukul (atau sedang menebas penghalang)
        boolean stay = targetClear || (work != null && !workIsLog);

        if (!stay && justArrived) {
            // sudah sampai di titik tujuan tapi target tetap belum bisa dipukul
            if (++rewalks > MAX_REWALKS) {
                leaveChop(mc);
                enter(State.AMBIL_DROP);
                return;
            }
            if (rewalks >= 2) allowLeaf = true;
        }
        justArrived = false;

        boolean walkerBusyWithLeaf = false;
        if (stay) {
            if (chopWalking) {
                walker.stop(mc);
                chopWalking = false;
            } else {
                InputHelper.releaseMovement(mc);
            }
        } else {
            // perlu mendekat: jalan SAMBIL tetap menebang batang lain yang terjangkau
            if (!chopWalking) {
                startWalkTo(mc, targetLog, false, true);
                chopWalking = true;
            }
            Walker.Status s = walker.tick(mc, work != null);
            if (s == Walker.Status.ARRIVED) {
                walker.stop(mc);
                chopWalking = false;
                justArrived = true;
            } else if (s == Walker.Status.FAILED) {
                fail();
                chopWalking = false;
                if (state != State.SELESAI) {
                    leaveChop(mc);
                    onWalkFail(mc);
                }
                return;
            }
            walkerBusyWithLeaf = walker.isClearing();
        }
        if (walkerBusyWithLeaf) return; // jalur terpaksa lewat daun: walker yang pegang kamera

        if (work == null) {
            BlockBreaker.release(mc); // belum ada yang terjangkau: jalan saja
            return;
        }

        if (lastWork == null || !lastWork.equals(work)) {
            lastWork = work;
            lastWorkBlock = w.getBlockState(work).getBlock();
            lastWorkWasLog = workIsLog;
            workTicks = 0;
            idleTicks = 0;
        }

        boolean mining = BlockBreaker.work(mc, p, work, workIsLog ? 3.0f : 14.0f);
        if (mining) {
            idleTicks = 0;
            workTicks++;
        } else {
            idleTicks++;
        }

        int limit = workIsLog ? AutoChopConfig.breakTimeoutTicks : 120;
        if (workTicks > limit || idleTicks > 80) {
            BlockBreaker.release(mc);
            if (workIsLog) {
                skippedLogs.add(work.asLong());
                if (work.equals(targetLog)) targetLog = null;
                lastWork = null;
                workTicks = 0;
                idleTicks = 0;
            } else {
                skipLog();
            }
            fail();
        }
    }

    // ---------------------------------------------------------------- AMBIL_DROP

    private static boolean isWanted(ItemStack s) {
        return s.isIn(ItemTags.LOGS) || s.isIn(ItemTags.SAPLINGS)
                || s.isOf(Items.STICK) || s.isOf(Items.APPLE);
    }

    private ItemEntity findDrop(ClientWorld w, ClientPlayerEntity p) {
        Box box = new Box(tree.base).expand(12.0);
        List<ItemEntity> items = w.getEntitiesByClass(ItemEntity.class, box,
                e -> !ignoredDrops.contains(e.getId()) && isWanted(e.getStack()));
        ItemEntity best = null;
        double bestD = Double.MAX_VALUE;
        for (ItemEntity e : items) {
            double d = e.squaredDistanceTo(p);
            if (d < bestD) {
                bestD = d;
                best = e;
            }
        }
        return best;
    }

    private Set<Long> dropGoals(ClientWorld w, ItemEntity it) {
        NavGrid grid = new NavGrid(w);
        Set<Long> goals = new HashSet<>();
        BlockPos c0 = it.getBlockPos();
        for (int dx = -1; dx <= 1; dx++) {
            for (int dy = -2; dy <= 1; dy++) {
                for (int dz = -1; dz <= 1; dz++) {
                    BlockPos c = c0.add(dx, dy, dz);
                    if (grid.valid(c)) goals.add(c.asLong());
                }
            }
        }
        return goals;
    }

    private void beginDropWalk(ClientWorld w, ItemEntity it) {
        dropAnchor = new Vec3d(it.getX(), it.getY(), it.getZ());
        walker.begin(dropGoals(w, it), dropAnchor, 1.5);
    }

    private void giveUpDrop(MinecraftClient mc) {
        if (dropTarget != null) ignoredDrops.add(dropTarget.getId());
        dropTarget = null;
        walker.stop(mc);
    }

    private void tickDrops(MinecraftClient mc) {
        BlockBreaker.release(mc);
        ClientPlayerEntity p = mc.player;
        ClientWorld w = mc.world;
        if (tree == null) {
            enter(State.CARI_POHON);
            return;
        }
        int wait = AutoChopConfig.productive ? 3 : 25; // beri waktu item muncul
        if (stateTicks < wait) {
            InputHelper.releaseMovement(mc);
            return;
        }

        if (dropTarget != null && dropTarget.isRemoved()) {
            dropTarget = null; // sudah terambil
            walker.stop(mc);
        }
        if (dropTarget == null) {
            ItemEntity next = findDrop(w, p);
            if (next == null) {
                walker.stop(mc);
                enter(State.TANAM_SAPLING);
                return;
            }
            dropTarget = next;
            dropTicks = 0;
            arrivedTicks = 0;
            beginDropWalk(w, next);
        } else {
            // item masih jatuh/terdorong: perbarui tujuan
            double mx = dropTarget.getX() - dropAnchor.x;
            double my = dropTarget.getY() - dropAnchor.y;
            double mz = dropTarget.getZ() - dropAnchor.z;
            if (mx * mx + my * my + mz * mz > 4.0) {
                beginDropWalk(w, dropTarget);
            }
        }

        dropTicks++;
        Walker.Status s = walker.tick(mc);
        if (s == Walker.Status.ARRIVED) {
            if (++arrivedTicks > 25) giveUpDrop(mc);
        } else if (s == Walker.Status.FAILED || dropTicks > 400) {
            giveUpDrop(mc);
        }
    }

    // ---------------------------------------------------------------- TANAM_SAPLING

    private static Item saplingFor(Block log) {
        Identifier id = Registries.BLOCK.getId(log);
        String path = id.getPath();
        String wood;
        if (path.endsWith("_log")) {
            wood = path.substring(0, path.length() - 4);
        } else if (path.endsWith("_wood")) {
            wood = path.substring(0, path.length() - 5);
        } else {
            return null;
        }
        String itemName = wood.equals("mangrove") ? "mangrove_propagule" : wood + "_sapling";
        Identifier sid = Identifier.of(id.getNamespace(), itemName);
        if (!Registries.ITEM.containsId(sid)) return null;
        return Registries.ITEM.get(sid);
    }

    private void tickPlant(MinecraftClient mc) {
        BlockBreaker.release(mc);
        ClientPlayerEntity p = mc.player;
        ClientWorld w = mc.world;
        if (tree == null) {
            enter(State.CARI_POHON);
            return;
        }
        if (!AutoChopConfig.autoPlant) {
            walker.stop(mc);
            finishTree();
            return;
        }

        BlockPos spot = tree.base;
        BlockState st = w.getBlockState(spot);
        if (st.isIn(BlockTags.SAPLINGS)) {
            if (placeAttempts > 0) {
                AutoChopStats.saplings++;
                success();
            }
            walker.stop(mc);
            finishTree();
            return;
        }

        Item sap = saplingFor(tree.baseBlock);
        int slot = sap == null ? -1 : InventoryHelper.findItemSlot(p.getInventory(), sap);
        if (!st.isAir() || !w.getBlockState(spot.down()).isIn(BlockTags.DIRT) || slot < 0) {
            walker.stop(mc);
            finishTree();
            return;
        }

        Vec3d hit = new Vec3d(spot.getX() + 0.5, spot.getY(), spot.getZ() + 0.5);
        boolean inWay = p.getBoundingBox().intersects(new Box(spot));
        double reach = p.getBlockInteractionRange();
        boolean ready = !inWay && p.getEyePos().distanceTo(hit) <= reach - 0.4 && p.isOnGround();

        if (!ready) {
            if (!plantWalking) {
                startWalkTo(mc, spot, true, false);
                plantWalking = true;
            }
            Walker.Status s = walker.tick(mc);
            if (s == Walker.Status.FAILED) {
                fail();
                walker.stop(mc);
                if (state != State.SELESAI) finishTree();
            } else if (s == Walker.Status.ARRIVED) {
                plantWalking = false;
            }
            return;
        }

        if (plantWalking) {
            walker.stop(mc);
            plantWalking = false;
        }
        InputHelper.releaseMovement(mc);

        if (!p.getMainHandStack().isOf(sap)) {
            InventoryHelper.moveToHotbar(mc, p, slot);
            return;
        }
        SmoothCamera.aimAt(p, hit);
        if (!SmoothCamera.aligned(p, 5.0f)) return;
        if (placeCooldown > 0) {
            placeCooldown--;
            return;
        }
        if (placeAttempts >= 4) {
            finishTree();
            return;
        }
        placeAttempts++;
        placeCooldown = AutoChopConfig.productive ? 3 : 6;
        BlockHitResult bhr = new BlockHitResult(hit, Direction.UP, spot.down(), false);
        mc.interactionManager.interactBlock(p, Hand.MAIN_HAND, bhr);
        p.swingHand(Hand.MAIN_HAND);
    }
}
