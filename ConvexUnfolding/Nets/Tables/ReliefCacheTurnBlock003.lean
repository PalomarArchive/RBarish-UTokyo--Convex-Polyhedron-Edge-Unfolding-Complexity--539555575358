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
theorem reliefcacheturn384 : (List.range' 384 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 384 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn392 : (List.range' 392 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 392 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn400 : (List.range' 400 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 400 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn408 : (List.range' 408 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 408 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn416 : (List.range' 416 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 416 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn424 : (List.range' 424 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 424 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn432 : (List.range' 432 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 432 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn440 : (List.range' 440 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 440 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn448 : (List.range' 448 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 448 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn456 : (List.range' 456 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 456 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn464 : (List.range' 464 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 464 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn472 : (List.range' 472 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 472 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn480 : (List.range' 480 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 480 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn488 : (List.range' 488 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 488 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn496 : (List.range' 496 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 496 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn504 : (List.range' 504 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 504 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
theorem checkRegionReliefCacheTurn3 (a : Nat) (lo : 384≤a) (hi : a<512) : RecordCache.checkTurn a=true := by
  by_cases s448 : a<448
  ·
    by_cases s416 : a<416
    ·
      by_cases s400 : a<400
      ·
        by_cases s392 : a<392
        ·
          exact List.all_eq_true.mp reliefcacheturn384 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn392 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s408 : a<408
        ·
          exact List.all_eq_true.mp reliefcacheturn400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn408 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s432 : a<432
      ·
        by_cases s424 : a<424
        ·
          exact List.all_eq_true.mp reliefcacheturn416 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn424 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s440 : a<440
        ·
          exact List.all_eq_true.mp reliefcacheturn432 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s480 : a<480
    ·
      by_cases s464 : a<464
      ·
        by_cases s456 : a<456
        ·
          exact List.all_eq_true.mp reliefcacheturn448 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn456 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s472 : a<472
        ·
          exact List.all_eq_true.mp reliefcacheturn464 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn472 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s496 : a<496
      ·
        by_cases s488 : a<488
        ·
          exact List.all_eq_true.mp reliefcacheturn480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn488 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s504 : a<504
        ·
          exact List.all_eq_true.mp reliefcacheturn496 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn504 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
