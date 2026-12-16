module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge36720 : (List.range' 36720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36740 : (List.range' 36740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36760 : (List.range' 36760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36780 : (List.range' 36780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36800 : (List.range' 36800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36820 : (List.range' 36820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36840 : (List.range' 36840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36860 : (List.range' 36860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36880 : (List.range' 36880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36900 : (List.range' 36900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36920 : (List.range' 36920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36940 : (List.range' 36940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36960 : (List.range' 36960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge36980 : (List.range' 36980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37000 : (List.range' 37000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37020 : (List.range' 37020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37040 : (List.range' 37040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37060 : (List.range' 37060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37080 : (List.range' 37080 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37100 : (List.range' 37100 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37120 : (List.range' 37120 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37140 : (List.range' 37140 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37160 : (List.range' 37160 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37180 : (List.range' 37180 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37200 : (List.range' 37200 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37220 : (List.range' 37220 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge37240 : (List.range' 37240 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge68 (a : Nat) (lo : 36720≤a) (hi : a<37260) : numericAngleCheck a=true := by
  by_cases s36980 : a<36980
  ·
    by_cases s36840 : a<36840
    ·
      by_cases s36780 : a<36780
      ·
        by_cases s36740 : a<36740
        ·
          exact List.all_eq_true.mp reliefangleedge36720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36760 : a<36760
          ·
            exact List.all_eq_true.mp reliefangleedge36740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s36800 : a<36800
        ·
          exact List.all_eq_true.mp reliefangleedge36780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36820 : a<36820
          ·
            exact List.all_eq_true.mp reliefangleedge36800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s36900 : a<36900
      ·
        by_cases s36860 : a<36860
        ·
          exact List.all_eq_true.mp reliefangleedge36840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36880 : a<36880
          ·
            exact List.all_eq_true.mp reliefangleedge36860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s36940 : a<36940
        ·
          by_cases s36920 : a<36920
          ·
            exact List.all_eq_true.mp reliefangleedge36900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s36960 : a<36960
          ·
            exact List.all_eq_true.mp reliefangleedge36940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge36960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s37120 : a<37120
    ·
      by_cases s37040 : a<37040
      ·
        by_cases s37000 : a<37000
        ·
          exact List.all_eq_true.mp reliefangleedge36980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37020 : a<37020
          ·
            exact List.all_eq_true.mp reliefangleedge37000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge37020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s37080 : a<37080
        ·
          by_cases s37060 : a<37060
          ·
            exact List.all_eq_true.mp reliefangleedge37040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge37060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37100 : a<37100
          ·
            exact List.all_eq_true.mp reliefangleedge37080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge37100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s37180 : a<37180
      ·
        by_cases s37140 : a<37140
        ·
          exact List.all_eq_true.mp reliefangleedge37120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37160 : a<37160
          ·
            exact List.all_eq_true.mp reliefangleedge37140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge37160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s37220 : a<37220
        ·
          by_cases s37200 : a<37200
          ·
            exact List.all_eq_true.mp reliefangleedge37180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge37200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s37240 : a<37240
          ·
            exact List.all_eq_true.mp reliefangleedge37220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge37240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
