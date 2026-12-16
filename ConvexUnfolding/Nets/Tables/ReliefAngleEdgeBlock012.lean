module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge6480 : (List.range' 6480 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6500 : (List.range' 6500 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6520 : (List.range' 6520 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6540 : (List.range' 6540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6560 : (List.range' 6560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6580 : (List.range' 6580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6600 : (List.range' 6600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6620 : (List.range' 6620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6640 : (List.range' 6640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6660 : (List.range' 6660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6680 : (List.range' 6680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6700 : (List.range' 6700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6720 : (List.range' 6720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6740 : (List.range' 6740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6760 : (List.range' 6760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6780 : (List.range' 6780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6800 : (List.range' 6800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6820 : (List.range' 6820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6840 : (List.range' 6840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6860 : (List.range' 6860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6880 : (List.range' 6880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6900 : (List.range' 6900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6920 : (List.range' 6920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6940 : (List.range' 6940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6960 : (List.range' 6960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge6980 : (List.range' 6980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge7000 : (List.range' 7000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge12 (a : Nat) (lo : 6480≤a) (hi : a<7020) : numericAngleCheck a=true := by
  by_cases s6740 : a<6740
  ·
    by_cases s6600 : a<6600
    ·
      by_cases s6540 : a<6540
      ·
        by_cases s6500 : a<6500
        ·
          exact List.all_eq_true.mp reliefangleedge6480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6520 : a<6520
          ·
            exact List.all_eq_true.mp reliefangleedge6500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6560 : a<6560
        ·
          exact List.all_eq_true.mp reliefangleedge6540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6580 : a<6580
          ·
            exact List.all_eq_true.mp reliefangleedge6560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6660 : a<6660
      ·
        by_cases s6620 : a<6620
        ·
          exact List.all_eq_true.mp reliefangleedge6600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6640 : a<6640
          ·
            exact List.all_eq_true.mp reliefangleedge6620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6700 : a<6700
        ·
          by_cases s6680 : a<6680
          ·
            exact List.all_eq_true.mp reliefangleedge6660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6720 : a<6720
          ·
            exact List.all_eq_true.mp reliefangleedge6700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s6880 : a<6880
    ·
      by_cases s6800 : a<6800
      ·
        by_cases s6760 : a<6760
        ·
          exact List.all_eq_true.mp reliefangleedge6740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6780 : a<6780
          ·
            exact List.all_eq_true.mp reliefangleedge6760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6840 : a<6840
        ·
          by_cases s6820 : a<6820
          ·
            exact List.all_eq_true.mp reliefangleedge6800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6860 : a<6860
          ·
            exact List.all_eq_true.mp reliefangleedge6840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6940 : a<6940
      ·
        by_cases s6900 : a<6900
        ·
          exact List.all_eq_true.mp reliefangleedge6880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6920 : a<6920
          ·
            exact List.all_eq_true.mp reliefangleedge6900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6980 : a<6980
        ·
          by_cases s6960 : a<6960
          ·
            exact List.all_eq_true.mp reliefangleedge6940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge6960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7000 : a<7000
          ·
            exact List.all_eq_true.mp reliefangleedge6980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge7000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
