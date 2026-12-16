module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge22680 : (List.range' 22680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22700 : (List.range' 22700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22720 : (List.range' 22720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22740 : (List.range' 22740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22760 : (List.range' 22760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22780 : (List.range' 22780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22800 : (List.range' 22800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22820 : (List.range' 22820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22840 : (List.range' 22840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22860 : (List.range' 22860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22880 : (List.range' 22880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22900 : (List.range' 22900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22920 : (List.range' 22920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22940 : (List.range' 22940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22960 : (List.range' 22960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge22980 : (List.range' 22980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23000 : (List.range' 23000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23020 : (List.range' 23020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23040 : (List.range' 23040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23060 : (List.range' 23060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23080 : (List.range' 23080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23100 : (List.range' 23100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23120 : (List.range' 23120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23140 : (List.range' 23140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23160 : (List.range' 23160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23180 : (List.range' 23180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge23200 : (List.range' 23200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge42 (a : Nat) (lo : 22680≤a) (hi : a<23220) : numericAngleCheck a=true := by
  by_cases s22940 : a<22940
  ·
    by_cases s22800 : a<22800
    ·
      by_cases s22740 : a<22740
      ·
        by_cases s22700 : a<22700
        ·
          exact List.all_eq_true.mp reliefangleedge22680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22720 : a<22720
          ·
            exact List.all_eq_true.mp reliefangleedge22700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s22760 : a<22760
        ·
          exact List.all_eq_true.mp reliefangleedge22740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22780 : a<22780
          ·
            exact List.all_eq_true.mp reliefangleedge22760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s22860 : a<22860
      ·
        by_cases s22820 : a<22820
        ·
          exact List.all_eq_true.mp reliefangleedge22800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22840 : a<22840
          ·
            exact List.all_eq_true.mp reliefangleedge22820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s22900 : a<22900
        ·
          by_cases s22880 : a<22880
          ·
            exact List.all_eq_true.mp reliefangleedge22860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22920 : a<22920
          ·
            exact List.all_eq_true.mp reliefangleedge22900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s23080 : a<23080
    ·
      by_cases s23000 : a<23000
      ·
        by_cases s22960 : a<22960
        ·
          exact List.all_eq_true.mp reliefangleedge22940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22980 : a<22980
          ·
            exact List.all_eq_true.mp reliefangleedge22960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge22980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23040 : a<23040
        ·
          by_cases s23020 : a<23020
          ·
            exact List.all_eq_true.mp reliefangleedge23000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23060 : a<23060
          ·
            exact List.all_eq_true.mp reliefangleedge23040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s23140 : a<23140
      ·
        by_cases s23100 : a<23100
        ·
          exact List.all_eq_true.mp reliefangleedge23080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23120 : a<23120
          ·
            exact List.all_eq_true.mp reliefangleedge23100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23180 : a<23180
        ·
          by_cases s23160 : a<23160
          ·
            exact List.all_eq_true.mp reliefangleedge23140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23200 : a<23200
          ·
            exact List.all_eq_true.mp reliefangleedge23180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge23200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
