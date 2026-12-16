module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge540 : (List.range' 540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge560 : (List.range' 560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge580 : (List.range' 580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge600 : (List.range' 600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge620 : (List.range' 620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge640 : (List.range' 640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge660 : (List.range' 660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge680 : (List.range' 680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge700 : (List.range' 700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge720 : (List.range' 720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge740 : (List.range' 740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge760 : (List.range' 760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge780 : (List.range' 780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge800 : (List.range' 800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge820 : (List.range' 820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge840 : (List.range' 840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge860 : (List.range' 860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge880 : (List.range' 880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge900 : (List.range' 900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge920 : (List.range' 920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge940 : (List.range' 940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge960 : (List.range' 960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge980 : (List.range' 980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1000 : (List.range' 1000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1020 : (List.range' 1020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1040 : (List.range' 1040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge1060 : (List.range' 1060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge1 (a : Nat) (lo : 540≤a) (hi : a<1080) : numericAngleCheck a=true := by
  by_cases s800 : a<800
  ·
    by_cases s660 : a<660
    ·
      by_cases s600 : a<600
      ·
        by_cases s560 : a<560
        ·
          exact List.all_eq_true.mp reliefangleedge540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s580 : a<580
          ·
            exact List.all_eq_true.mp reliefangleedge560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s620 : a<620
        ·
          exact List.all_eq_true.mp reliefangleedge600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s640 : a<640
          ·
            exact List.all_eq_true.mp reliefangleedge620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s720 : a<720
      ·
        by_cases s680 : a<680
        ·
          exact List.all_eq_true.mp reliefangleedge660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s700 : a<700
          ·
            exact List.all_eq_true.mp reliefangleedge680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s760 : a<760
        ·
          by_cases s740 : a<740
          ·
            exact List.all_eq_true.mp reliefangleedge720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s780 : a<780
          ·
            exact List.all_eq_true.mp reliefangleedge760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s940 : a<940
    ·
      by_cases s860 : a<860
      ·
        by_cases s820 : a<820
        ·
          exact List.all_eq_true.mp reliefangleedge800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s840 : a<840
          ·
            exact List.all_eq_true.mp reliefangleedge820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s900 : a<900
        ·
          by_cases s880 : a<880
          ·
            exact List.all_eq_true.mp reliefangleedge860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s920 : a<920
          ·
            exact List.all_eq_true.mp reliefangleedge900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1000 : a<1000
      ·
        by_cases s960 : a<960
        ·
          exact List.all_eq_true.mp reliefangleedge940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s980 : a<980
          ·
            exact List.all_eq_true.mp reliefangleedge960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1040 : a<1040
        ·
          by_cases s1020 : a<1020
          ·
            exact List.all_eq_true.mp reliefangleedge1000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1060 : a<1060
          ·
            exact List.all_eq_true.mp reliefangleedge1040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge1060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
