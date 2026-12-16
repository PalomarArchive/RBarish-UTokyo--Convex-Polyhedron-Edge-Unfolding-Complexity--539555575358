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
theorem reliefcacheturn640 : (List.range' 640 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 640 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn648 : (List.range' 648 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 648 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn656 : (List.range' 656 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 656 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn664 : (List.range' 664 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 664 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn672 : (List.range' 672 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 672 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn680 : (List.range' 680 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 680 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn688 : (List.range' 688 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 688 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn696 : (List.range' 696 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 696 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn704 : (List.range' 704 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 704 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn712 : (List.range' 712 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 712 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn720 : (List.range' 720 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 720 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn728 : (List.range' 728 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 728 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn736 : (List.range' 736 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 736 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn744 : (List.range' 744 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 744 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn752 : (List.range' 752 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 752 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn760 : (List.range' 760 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 760 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
theorem checkRegionReliefCacheTurn5 (a : Nat) (lo : 640≤a) (hi : a<768) : RecordCache.checkTurn a=true := by
  by_cases s704 : a<704
  ·
    by_cases s672 : a<672
    ·
      by_cases s656 : a<656
      ·
        by_cases s648 : a<648
        ·
          exact List.all_eq_true.mp reliefcacheturn640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn648 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s664 : a<664
        ·
          exact List.all_eq_true.mp reliefcacheturn656 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn664 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s688 : a<688
      ·
        by_cases s680 : a<680
        ·
          exact List.all_eq_true.mp reliefcacheturn672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s696 : a<696
        ·
          exact List.all_eq_true.mp reliefcacheturn688 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn696 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s736 : a<736
    ·
      by_cases s720 : a<720
      ·
        by_cases s712 : a<712
        ·
          exact List.all_eq_true.mp reliefcacheturn704 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn712 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s728 : a<728
        ·
          exact List.all_eq_true.mp reliefcacheturn720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn728 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s752 : a<752
      ·
        by_cases s744 : a<744
        ·
          exact List.all_eq_true.mp reliefcacheturn736 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn744 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s760 : a<760
        ·
          exact List.all_eq_true.mp reliefcacheturn752 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
