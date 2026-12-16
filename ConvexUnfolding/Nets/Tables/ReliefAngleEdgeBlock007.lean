module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge3780 : (List.range' 3780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3800 : (List.range' 3800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3820 : (List.range' 3820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3840 : (List.range' 3840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3860 : (List.range' 3860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3880 : (List.range' 3880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3900 : (List.range' 3900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3920 : (List.range' 3920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3940 : (List.range' 3940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3960 : (List.range' 3960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge3980 : (List.range' 3980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4000 : (List.range' 4000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4020 : (List.range' 4020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4040 : (List.range' 4040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4060 : (List.range' 4060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4080 : (List.range' 4080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4100 : (List.range' 4100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4120 : (List.range' 4120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4140 : (List.range' 4140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4160 : (List.range' 4160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4180 : (List.range' 4180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4200 : (List.range' 4200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4220 : (List.range' 4220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4240 : (List.range' 4240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4260 : (List.range' 4260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4280 : (List.range' 4280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge4300 : (List.range' 4300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge7 (a : Nat) (lo : 3780≤a) (hi : a<4320) : numericAngleCheck a=true := by
  by_cases s4040 : a<4040
  ·
    by_cases s3900 : a<3900
    ·
      by_cases s3840 : a<3840
      ·
        by_cases s3800 : a<3800
        ·
          exact List.all_eq_true.mp reliefangleedge3780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3820 : a<3820
          ·
            exact List.all_eq_true.mp reliefangleedge3800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3860 : a<3860
        ·
          exact List.all_eq_true.mp reliefangleedge3840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3880 : a<3880
          ·
            exact List.all_eq_true.mp reliefangleedge3860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3960 : a<3960
      ·
        by_cases s3920 : a<3920
        ·
          exact List.all_eq_true.mp reliefangleedge3900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3940 : a<3940
          ·
            exact List.all_eq_true.mp reliefangleedge3920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4000 : a<4000
        ·
          by_cases s3980 : a<3980
          ·
            exact List.all_eq_true.mp reliefangleedge3960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge3980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4020 : a<4020
          ·
            exact List.all_eq_true.mp reliefangleedge4000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s4180 : a<4180
    ·
      by_cases s4100 : a<4100
      ·
        by_cases s4060 : a<4060
        ·
          exact List.all_eq_true.mp reliefangleedge4040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4080 : a<4080
          ·
            exact List.all_eq_true.mp reliefangleedge4060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4140 : a<4140
        ·
          by_cases s4120 : a<4120
          ·
            exact List.all_eq_true.mp reliefangleedge4100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4160 : a<4160
          ·
            exact List.all_eq_true.mp reliefangleedge4140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4240 : a<4240
      ·
        by_cases s4200 : a<4200
        ·
          exact List.all_eq_true.mp reliefangleedge4180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4220 : a<4220
          ·
            exact List.all_eq_true.mp reliefangleedge4200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4280 : a<4280
        ·
          by_cases s4260 : a<4260
          ·
            exact List.all_eq_true.mp reliefangleedge4240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4300 : a<4300
          ·
            exact List.all_eq_true.mp reliefangleedge4280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge4300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
