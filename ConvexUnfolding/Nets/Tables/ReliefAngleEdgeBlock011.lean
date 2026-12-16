module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge5940 : (List.range' 5940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5960 : (List.range' 5960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge5980 : (List.range' 5980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6000 : (List.range' 6000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6020 : (List.range' 6020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6040 : (List.range' 6040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6060 : (List.range' 6060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6080 : (List.range' 6080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6100 : (List.range' 6100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6120 : (List.range' 6120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6140 : (List.range' 6140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6160 : (List.range' 6160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6180 : (List.range' 6180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6200 : (List.range' 6200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6220 : (List.range' 6220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6240 : (List.range' 6240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6260 : (List.range' 6260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6280 : (List.range' 6280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6300 : (List.range' 6300 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6320 : (List.range' 6320 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6340 : (List.range' 6340 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6360 : (List.range' 6360 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6380 : (List.range' 6380 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6400 : (List.range' 6400 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6420 : (List.range' 6420 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6440 : (List.range' 6440 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6460 : (List.range' 6460 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge11 (a : Nat) (lo : 5940≤a) (hi : a<6480) : numericAngleCheck a=true := by
  by_cases s6200 : a<6200
  ·
    by_cases s6060 : a<6060
    ·
      by_cases s6000 : a<6000
      ·
        by_cases s5960 : a<5960
        ·
          exact List.all_eq_true.mp reliefangleedge5940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5980 : a<5980
          ·
            exact List.all_eq_true.mp reliefangleedge5960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge5980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6020 : a<6020
        ·
          exact List.all_eq_true.mp reliefangleedge6000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6040 : a<6040
          ·
            exact List.all_eq_true.mp reliefangleedge6020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6120 : a<6120
      ·
        by_cases s6080 : a<6080
        ·
          exact List.all_eq_true.mp reliefangleedge6060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6100 : a<6100
          ·
            exact List.all_eq_true.mp reliefangleedge6080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6160 : a<6160
        ·
          by_cases s6140 : a<6140
          ·
            exact List.all_eq_true.mp reliefangleedge6120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6180 : a<6180
          ·
            exact List.all_eq_true.mp reliefangleedge6160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s6340 : a<6340
    ·
      by_cases s6260 : a<6260
      ·
        by_cases s6220 : a<6220
        ·
          exact List.all_eq_true.mp reliefangleedge6200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6240 : a<6240
          ·
            exact List.all_eq_true.mp reliefangleedge6220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6300 : a<6300
        ·
          by_cases s6280 : a<6280
          ·
            exact List.all_eq_true.mp reliefangleedge6260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6320 : a<6320
          ·
            exact List.all_eq_true.mp reliefangleedge6300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6400 : a<6400
      ·
        by_cases s6360 : a<6360
        ·
          exact List.all_eq_true.mp reliefangleedge6340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6380 : a<6380
          ·
            exact List.all_eq_true.mp reliefangleedge6360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6440 : a<6440
        ·
          by_cases s6420 : a<6420
          ·
            exact List.all_eq_true.mp reliefangleedge6400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6460 : a<6460
          ·
            exact List.all_eq_true.mp reliefangleedge6440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
