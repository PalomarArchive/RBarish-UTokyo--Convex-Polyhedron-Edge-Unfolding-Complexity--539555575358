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
theorem reliefcacheturn1408 : (List.range' 1408 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1408 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1416 : (List.range' 1416 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1416 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1424 : (List.range' 1424 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1424 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1432 : (List.range' 1432 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1432 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1440 : (List.range' 1440 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1440 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1448 : (List.range' 1448 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1448 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1456 : (List.range' 1456 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1456 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1464 : (List.range' 1464 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1464 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1472 : (List.range' 1472 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1472 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1480 : (List.range' 1480 6).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1480 6 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
theorem checkRegionReliefCacheTurn11 (a : Nat) (lo : 1408≤a) (hi : a<1486) : RecordCache.checkTurn a=true := by
  by_cases s1448 : a<1448
  ·
    by_cases s1424 : a<1424
    ·
      by_cases s1416 : a<1416
      ·
        exact List.all_eq_true.mp reliefcacheturn1408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp reliefcacheturn1416 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1432 : a<1432
      ·
        exact List.all_eq_true.mp reliefcacheturn1424 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1440 : a<1440
        ·
          exact List.all_eq_true.mp reliefcacheturn1432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1464 : a<1464
    ·
      by_cases s1456 : a<1456
      ·
        exact List.all_eq_true.mp reliefcacheturn1448 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        exact List.all_eq_true.mp reliefcacheturn1456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1472 : a<1472
      ·
        exact List.all_eq_true.mp reliefcacheturn1464 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1480 : a<1480
        ·
          exact List.all_eq_true.mp reliefcacheturn1472 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
