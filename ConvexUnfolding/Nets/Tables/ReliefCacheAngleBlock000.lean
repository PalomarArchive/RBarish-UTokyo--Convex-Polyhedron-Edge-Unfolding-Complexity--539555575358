module
public import ConvexUnfolding.Nets.Tables.ReliefLookupRecordFast
public import ConvexUnfolding.Nets.Tables.ReliefRecordLatticeData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefcacheangle0 : (List.range' 0 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle16 : (List.range' 16 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle32 : (List.range' 32 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle48 : (List.range' 48 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle64 : (List.range' 64 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle80 : (List.range' 80 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle96 : (List.range' 96 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle112 : (List.range' 112 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle128 : (List.range' 128 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle144 : (List.range' 144 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle160 : (List.range' 160 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle176 : (List.range' 176 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle192 : (List.range' 192 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle208 : (List.range' 208 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle224 : (List.range' 224 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefcacheangle240 : (List.range' 240 16).all RecordCache.checkAngle=true := by rw [← RecordCache.Fast.checkAngleF_eq]; decide +kernel
theorem checkRegionReliefCacheAngle0 (a : Nat) (lo : 0≤a) (hi : a<256) : RecordCache.checkAngle a=true := by
  by_cases s128 : a<128
  ·
    by_cases s64 : a<64
    ·
      by_cases s32 : a<32
      ·
        by_cases s16 : a<16
        ·
          exact List.all_eq_true.mp reliefcacheangle0 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle16 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s48 : a<48
        ·
          exact List.all_eq_true.mp reliefcacheangle32 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle48 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s96 : a<96
      ·
        by_cases s80 : a<80
        ·
          exact List.all_eq_true.mp reliefcacheangle64 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle80 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s112 : a<112
        ·
          exact List.all_eq_true.mp reliefcacheangle96 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle112 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s192 : a<192
    ·
      by_cases s160 : a<160
      ·
        by_cases s144 : a<144
        ·
          exact List.all_eq_true.mp reliefcacheangle128 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle144 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s176 : a<176
        ·
          exact List.all_eq_true.mp reliefcacheangle160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle176 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s224 : a<224
      ·
        by_cases s208 : a<208
        ·
          exact List.all_eq_true.mp reliefcacheangle192 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle208 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s240 : a<240
        ·
          exact List.all_eq_true.mp reliefcacheangle224 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefcacheangle240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
