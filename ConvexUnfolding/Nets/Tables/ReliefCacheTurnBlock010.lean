module
public import ConvexUnfolding.Nets.Tables.ReliefLookupStored
public import ConvexUnfolding.Nets.Tables.ReliefPhysicalStored
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefcacheturn1280 : (List.range' 1280 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1280 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1288 : (List.range' 1288 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1288 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1296 : (List.range' 1296 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1296 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1304 : (List.range' 1304 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1304 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1312 : (List.range' 1312 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1312 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1320 : (List.range' 1320 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1320 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1328 : (List.range' 1328 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1328 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1336 : (List.range' 1336 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1336 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1344 : (List.range' 1344 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1344 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1352 : (List.range' 1352 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1352 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1360 : (List.range' 1360 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1360 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1368 : (List.range' 1368 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1368 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1376 : (List.range' 1376 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1376 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1384 : (List.range' 1384 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1384 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1392 : (List.range' 1392 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1392 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1400 : (List.range' 1400 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1400 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
theorem checkRegionReliefCacheTurn10 (a : Nat) (lo : 1280≤a) (hi : a<1408) : RecordCache.checkTurn a=true := by
  by_cases s1344 : a<1344
  ·
    by_cases s1312 : a<1312
    ·
      by_cases s1296 : a<1296
      ·
        by_cases s1288 : a<1288
        ·
          exact List.all_eq_true.mp reliefcacheturn1280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1288 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1304 : a<1304
        ·
          exact List.all_eq_true.mp reliefcacheturn1296 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1304 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1328 : a<1328
      ·
        by_cases s1320 : a<1320
        ·
          exact List.all_eq_true.mp reliefcacheturn1312 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1336 : a<1336
        ·
          exact List.all_eq_true.mp reliefcacheturn1328 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1336 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1376 : a<1376
    ·
      by_cases s1360 : a<1360
      ·
        by_cases s1352 : a<1352
        ·
          exact List.all_eq_true.mp reliefcacheturn1344 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1352 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1368 : a<1368
        ·
          exact List.all_eq_true.mp reliefcacheturn1360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1368 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1392 : a<1392
      ·
        by_cases s1384 : a<1384
        ·
          exact List.all_eq_true.mp reliefcacheturn1376 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1400 : a<1400
        ·
          exact List.all_eq_true.mp reliefcacheturn1392 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
