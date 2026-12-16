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
theorem reliefcacheturn1152 : (List.range' 1152 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1152 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1160 : (List.range' 1160 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1160 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1168 : (List.range' 1168 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1168 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1176 : (List.range' 1176 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1176 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1184 : (List.range' 1184 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1184 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1192 : (List.range' 1192 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1192 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1200 : (List.range' 1200 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1200 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1208 : (List.range' 1208 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1208 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1216 : (List.range' 1216 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1216 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1224 : (List.range' 1224 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1224 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1232 : (List.range' 1232 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1232 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1240 : (List.range' 1240 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1240 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1248 : (List.range' 1248 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1248 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1256 : (List.range' 1256 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1256 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1264 : (List.range' 1264 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1264 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefcacheturn1272 : (List.range' 1272 8).all RecordCache.checkTurn=true := RecordCache.stored_turn_range 1272 8 (by rw [← RecordCache.Fast.storedTurnF_eq]; decide +kernel)
theorem checkRegionReliefCacheTurn9 (a : Nat) (lo : 1152≤a) (hi : a<1280) : RecordCache.checkTurn a=true := by
  by_cases s1216 : a<1216
  ·
    by_cases s1184 : a<1184
    ·
      by_cases s1168 : a<1168
      ·
        by_cases s1160 : a<1160
        ·
          exact List.all_eq_true.mp reliefcacheturn1152 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1176 : a<1176
        ·
          exact List.all_eq_true.mp reliefcacheturn1168 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1176 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1200 : a<1200
      ·
        by_cases s1192 : a<1192
        ·
          exact List.all_eq_true.mp reliefcacheturn1184 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1208 : a<1208
        ·
          exact List.all_eq_true.mp reliefcacheturn1200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1208 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1248 : a<1248
    ·
      by_cases s1232 : a<1232
      ·
        by_cases s1224 : a<1224
        ·
          exact List.all_eq_true.mp reliefcacheturn1216 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1224 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1240 : a<1240
        ·
          exact List.all_eq_true.mp reliefcacheturn1232 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1264 : a<1264
      ·
        by_cases s1256 : a<1256
        ·
          exact List.all_eq_true.mp reliefcacheturn1248 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1256 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1272 : a<1272
        ·
          exact List.all_eq_true.mp reliefcacheturn1264 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn1272 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
