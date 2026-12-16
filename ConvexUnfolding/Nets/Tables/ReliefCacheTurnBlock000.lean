module
public import ConvexUnfolding.Nets.Tables.ReliefLookupFace
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefcacheturn0 : (List.range' 0 8).all RecordCache.checkTurn=true := by rw [← RecordCache.Fast.checkTurnF2_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheturn8 : (List.range' 8 8).all RecordCache.checkTurn=true := by rw [← RecordCache.Fast.checkTurnF2_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheturn16 : (List.range' 16 8).all RecordCache.checkTurn=true := by rw [← RecordCache.Fast.checkTurnF2_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheturn24 : (List.range' 24 8).all RecordCache.checkTurn=true := by rw [← RecordCache.Fast.checkTurnF2_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheturn32 : (List.range' 32 8).all RecordCache.checkTurn=true := by rw [← RecordCache.Fast.checkTurnF2_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheturn40 : (List.range' 40 8).all RecordCache.checkTurn=true := by rw [← RecordCache.Fast.checkTurnF2_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheturn48 : (List.range' 48 8).all RecordCache.checkTurn=true := by rw [← RecordCache.Fast.checkTurnF2_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheturn56 : (List.range' 56 8).all RecordCache.checkTurn=true := by rw [← RecordCache.Fast.checkTurnF2_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheturn64 : (List.range' 64 8).all RecordCache.checkTurn=true := by rw [← RecordCache.Fast.checkTurnF2_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheturn72 : (List.range' 72 8).all RecordCache.checkTurn=true := by rw [← RecordCache.Fast.checkTurnF2_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheturn80 : (List.range' 80 8).all RecordCache.checkTurn=true := by rw [← RecordCache.Fast.checkTurnF2_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheturn88 : (List.range' 88 8).all RecordCache.checkTurn=true := by rw [← RecordCache.Fast.checkTurnF2_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheturn96 : (List.range' 96 8).all RecordCache.checkTurn=true := by rw [← RecordCache.Fast.checkTurnF2_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheturn104 : (List.range' 104 8).all RecordCache.checkTurn=true := by rw [← RecordCache.Fast.checkTurnF2_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheturn112 : (List.range' 112 8).all RecordCache.checkTurn=true := by rw [← RecordCache.Fast.checkTurnF2_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheturn120 : (List.range' 120 8).all RecordCache.checkTurn=true := by rw [← RecordCache.Fast.checkTurnF2_eq]; decide +kernel
theorem checkRegionReliefCacheTurn0 (a : Nat) (lo : 0≤a) (hi : a<128) : RecordCache.checkTurn a=true := by
  by_cases s64 : a<64
  ·
    by_cases s32 : a<32
    ·
      by_cases s16 : a<16
      ·
        by_cases s8 : a<8
        ·
          exact List.all_eq_true.mp reliefcacheturn0 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn8 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24 : a<24
        ·
          exact List.all_eq_true.mp reliefcacheturn16 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn24 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s48 : a<48
      ·
        by_cases s40 : a<40
        ·
          exact List.all_eq_true.mp reliefcacheturn32 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn40 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s56 : a<56
        ·
          exact List.all_eq_true.mp reliefcacheturn48 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn56 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s96 : a<96
    ·
      by_cases s80 : a<80
      ·
        by_cases s72 : a<72
        ·
          exact List.all_eq_true.mp reliefcacheturn64 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn72 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s88 : a<88
        ·
          exact List.all_eq_true.mp reliefcacheturn80 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn88 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s112 : a<112
      ·
        by_cases s104 : a<104
        ·
          exact List.all_eq_true.mp reliefcacheturn96 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn104 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s120 : a<120
        ·
          exact List.all_eq_true.mp reliefcacheturn112 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheturn120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
