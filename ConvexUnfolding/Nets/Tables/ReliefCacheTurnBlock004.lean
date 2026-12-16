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
theorem reliefcacheturn512 : (List.range' 512 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 512 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn520 : (List.range' 520 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 520 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn528 : (List.range' 528 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 528 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn536 : (List.range' 536 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 536 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn544 : (List.range' 544 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 544 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn552 : (List.range' 552 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 552 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn560 : (List.range' 560 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 560 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn568 : (List.range' 568 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 568 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn576 : (List.range' 576 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 576 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn584 : (List.range' 584 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 584 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn592 : (List.range' 592 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 592 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn600 : (List.range' 600 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 600 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn608 : (List.range' 608 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 608 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn616 : (List.range' 616 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 616 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn624 : (List.range' 624 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 624 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn632 : (List.range' 632 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 632 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
theorem checkRegionReliefCacheTurn4 (a : Nat) (lo : 512≤a) (hi : a<640) : RecordCache.checkTurn a=true := by
  by_cases s576 : a<576
  ·
    by_cases s544 : a<544
    ·
      by_cases s528 : a<528
      ·
        by_cases s520 : a<520
        ·
          exact List.all_eq_true.mp reliefcacheturn512 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s536 : a<536
        ·
          exact List.all_eq_true.mp reliefcacheturn528 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn536 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s560 : a<560
      ·
        by_cases s552 : a<552
        ·
          exact List.all_eq_true.mp reliefcacheturn544 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn552 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s568 : a<568
        ·
          exact List.all_eq_true.mp reliefcacheturn560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn568 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s608 : a<608
    ·
      by_cases s592 : a<592
      ·
        by_cases s584 : a<584
        ·
          exact List.all_eq_true.mp reliefcacheturn576 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn584 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s600 : a<600
        ·
          exact List.all_eq_true.mp reliefcacheturn592 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s624 : a<624
      ·
        by_cases s616 : a<616
        ·
          exact List.all_eq_true.mp reliefcacheturn608 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn616 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s632 : a<632
        ·
          exact List.all_eq_true.mp reliefcacheturn624 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn632 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
