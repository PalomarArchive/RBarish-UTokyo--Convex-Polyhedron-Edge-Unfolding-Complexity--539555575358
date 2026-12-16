module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge35640 : (List.range' 35640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35660 : (List.range' 35660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35680 : (List.range' 35680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35700 : (List.range' 35700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35720 : (List.range' 35720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35740 : (List.range' 35740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35760 : (List.range' 35760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35780 : (List.range' 35780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35800 : (List.range' 35800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35820 : (List.range' 35820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35840 : (List.range' 35840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35860 : (List.range' 35860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35880 : (List.range' 35880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35900 : (List.range' 35900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35920 : (List.range' 35920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35940 : (List.range' 35940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35960 : (List.range' 35960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge35980 : (List.range' 35980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36000 : (List.range' 36000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36020 : (List.range' 36020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36040 : (List.range' 36040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36060 : (List.range' 36060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36080 : (List.range' 36080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36100 : (List.range' 36100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36120 : (List.range' 36120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36140 : (List.range' 36140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36160 : (List.range' 36160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge66 (a : Nat) (lo : 35640≤a) (hi : a<36180) : numericAngleCheck a=true := by
  by_cases s35900 : a<35900
  ·
    by_cases s35760 : a<35760
    ·
      by_cases s35700 : a<35700
      ·
        by_cases s35660 : a<35660
        ·
          exact List.all_eq_true.mp reliefangleedge35640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35680 : a<35680
          ·
            exact List.all_eq_true.mp reliefangleedge35660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s35720 : a<35720
        ·
          exact List.all_eq_true.mp reliefangleedge35700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35740 : a<35740
          ·
            exact List.all_eq_true.mp reliefangleedge35720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s35820 : a<35820
      ·
        by_cases s35780 : a<35780
        ·
          exact List.all_eq_true.mp reliefangleedge35760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35800 : a<35800
          ·
            exact List.all_eq_true.mp reliefangleedge35780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s35860 : a<35860
        ·
          by_cases s35840 : a<35840
          ·
            exact List.all_eq_true.mp reliefangleedge35820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35880 : a<35880
          ·
            exact List.all_eq_true.mp reliefangleedge35860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s36040 : a<36040
    ·
      by_cases s35960 : a<35960
      ·
        by_cases s35920 : a<35920
        ·
          exact List.all_eq_true.mp reliefangleedge35900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s35940 : a<35940
          ·
            exact List.all_eq_true.mp reliefangleedge35920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s36000 : a<36000
        ·
          by_cases s35980 : a<35980
          ·
            exact List.all_eq_true.mp reliefangleedge35960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge35980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36020 : a<36020
          ·
            exact List.all_eq_true.mp reliefangleedge36000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s36100 : a<36100
      ·
        by_cases s36060 : a<36060
        ·
          exact List.all_eq_true.mp reliefangleedge36040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36080 : a<36080
          ·
            exact List.all_eq_true.mp reliefangleedge36060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s36140 : a<36140
        ·
          by_cases s36120 : a<36120
          ·
            exact List.all_eq_true.mp reliefangleedge36100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36160 : a<36160
          ·
            exact List.all_eq_true.mp reliefangleedge36140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
