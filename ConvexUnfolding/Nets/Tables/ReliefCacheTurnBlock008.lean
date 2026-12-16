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
theorem reliefcacheturn1024 : (List.range' 1024 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1024 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1032 : (List.range' 1032 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1032 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1040 : (List.range' 1040 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1040 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1048 : (List.range' 1048 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1048 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1056 : (List.range' 1056 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1056 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1064 : (List.range' 1064 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1064 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1072 : (List.range' 1072 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1072 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1080 : (List.range' 1080 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1080 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1088 : (List.range' 1088 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1088 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1096 : (List.range' 1096 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1096 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1104 : (List.range' 1104 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1104 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1112 : (List.range' 1112 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1112 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1120 : (List.range' 1120 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1120 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1128 : (List.range' 1128 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1128 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1136 : (List.range' 1136 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1136 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1144 : (List.range' 1144 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1144 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
theorem checkRegionReliefCacheTurn8 (a : Nat) (lo : 1024≤a) (hi : a<1152) : RecordCache.checkTurn a=true := by
  by_cases s1088 : a<1088
  ·
    by_cases s1056 : a<1056
    ·
      by_cases s1040 : a<1040
      ·
        by_cases s1032 : a<1032
        ·
          exact List.all_eq_true.mp reliefcacheturn1024 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1032 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1048 : a<1048
        ·
          exact List.all_eq_true.mp reliefcacheturn1040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1048 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1072 : a<1072
      ·
        by_cases s1064 : a<1064
        ·
          exact List.all_eq_true.mp reliefcacheturn1056 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1064 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1080 : a<1080
        ·
          exact List.all_eq_true.mp reliefcacheturn1072 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1120 : a<1120
    ·
      by_cases s1104 : a<1104
      ·
        by_cases s1096 : a<1096
        ·
          exact List.all_eq_true.mp reliefcacheturn1088 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1096 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1112 : a<1112
        ·
          exact List.all_eq_true.mp reliefcacheturn1104 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1112 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1136 : a<1136
      ·
        by_cases s1128 : a<1128
        ·
          exact List.all_eq_true.mp reliefcacheturn1120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1128 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1144 : a<1144
        ·
          exact List.all_eq_true.mp reliefcacheturn1136 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
