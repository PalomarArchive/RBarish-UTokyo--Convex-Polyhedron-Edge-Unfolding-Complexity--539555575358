module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge23760 : (List.range' 23760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23780 : (List.range' 23780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23800 : (List.range' 23800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23820 : (List.range' 23820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23840 : (List.range' 23840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23860 : (List.range' 23860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23880 : (List.range' 23880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23900 : (List.range' 23900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23920 : (List.range' 23920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23940 : (List.range' 23940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23960 : (List.range' 23960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23980 : (List.range' 23980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24000 : (List.range' 24000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24020 : (List.range' 24020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24040 : (List.range' 24040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24060 : (List.range' 24060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24080 : (List.range' 24080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24100 : (List.range' 24100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24120 : (List.range' 24120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24140 : (List.range' 24140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24160 : (List.range' 24160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24180 : (List.range' 24180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24200 : (List.range' 24200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24220 : (List.range' 24220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24240 : (List.range' 24240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24260 : (List.range' 24260 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge24280 : (List.range' 24280 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge44 (a : Nat) (lo : 23760≤a) (hi : a<24300) : numericAngleCheck a=true := by
  by_cases s24020 : a<24020
  ·
    by_cases s23880 : a<23880
    ·
      by_cases s23820 : a<23820
      ·
        by_cases s23780 : a<23780
        ·
          exact List.all_eq_true.mp reliefangleedge23760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23800 : a<23800
          ·
            exact List.all_eq_true.mp reliefangleedge23780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23840 : a<23840
        ·
          exact List.all_eq_true.mp reliefangleedge23820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23860 : a<23860
          ·
            exact List.all_eq_true.mp reliefangleedge23840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s23940 : a<23940
      ·
        by_cases s23900 : a<23900
        ·
          exact List.all_eq_true.mp reliefangleedge23880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23920 : a<23920
          ·
            exact List.all_eq_true.mp reliefangleedge23900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23980 : a<23980
        ·
          by_cases s23960 : a<23960
          ·
            exact List.all_eq_true.mp reliefangleedge23940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24000 : a<24000
          ·
            exact List.all_eq_true.mp reliefangleedge23980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s24160 : a<24160
    ·
      by_cases s24080 : a<24080
      ·
        by_cases s24040 : a<24040
        ·
          exact List.all_eq_true.mp reliefangleedge24020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24060 : a<24060
          ·
            exact List.all_eq_true.mp reliefangleedge24040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24120 : a<24120
        ·
          by_cases s24100 : a<24100
          ·
            exact List.all_eq_true.mp reliefangleedge24080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24140 : a<24140
          ·
            exact List.all_eq_true.mp reliefangleedge24120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s24220 : a<24220
      ·
        by_cases s24180 : a<24180
        ·
          exact List.all_eq_true.mp reliefangleedge24160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24200 : a<24200
          ·
            exact List.all_eq_true.mp reliefangleedge24180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s24260 : a<24260
        ·
          by_cases s24240 : a<24240
          ·
            exact List.all_eq_true.mp reliefangleedge24220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s24280 : a<24280
          ·
            exact List.all_eq_true.mp reliefangleedge24260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge24280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
