module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleedge27540 : (List.range' 27540 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27560 : (List.range' 27560 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27580 : (List.range' 27580 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27600 : (List.range' 27600 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27620 : (List.range' 27620 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27640 : (List.range' 27640 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27660 : (List.range' 27660 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27680 : (List.range' 27680 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27700 : (List.range' 27700 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27720 : (List.range' 27720 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27740 : (List.range' 27740 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27760 : (List.range' 27760 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27780 : (List.range' 27780 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27800 : (List.range' 27800 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27820 : (List.range' 27820 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27840 : (List.range' 27840 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27860 : (List.range' 27860 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27880 : (List.range' 27880 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27900 : (List.range' 27900 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27920 : (List.range' 27920 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27940 : (List.range' 27940 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27960 : (List.range' 27960 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge27980 : (List.range' 27980 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28000 : (List.range' 28000 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28020 : (List.range' 28020 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28040 : (List.range' 28040 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleedge28060 : (List.range' 28060 20).all numericAngleCheck=true := by rw [← Lookup.angleCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleEdge51 (a : Nat) (lo : 27540≤a) (hi : a<28080) : numericAngleCheck a=true := by
  by_cases s27800 : a<27800
  ·
    by_cases s27660 : a<27660
    ·
      by_cases s27600 : a<27600
      ·
        by_cases s27560 : a<27560
        ·
          exact List.all_eq_true.mp reliefangleedge27540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27580 : a<27580
          ·
            exact List.all_eq_true.mp reliefangleedge27560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s27620 : a<27620
        ·
          exact List.all_eq_true.mp reliefangleedge27600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27640 : a<27640
          ·
            exact List.all_eq_true.mp reliefangleedge27620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s27720 : a<27720
      ·
        by_cases s27680 : a<27680
        ·
          exact List.all_eq_true.mp reliefangleedge27660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27700 : a<27700
          ·
            exact List.all_eq_true.mp reliefangleedge27680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s27760 : a<27760
        ·
          by_cases s27740 : a<27740
          ·
            exact List.all_eq_true.mp reliefangleedge27720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27780 : a<27780
          ·
            exact List.all_eq_true.mp reliefangleedge27760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s27940 : a<27940
    ·
      by_cases s27860 : a<27860
      ·
        by_cases s27820 : a<27820
        ·
          exact List.all_eq_true.mp reliefangleedge27800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27840 : a<27840
          ·
            exact List.all_eq_true.mp reliefangleedge27820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s27900 : a<27900
        ·
          by_cases s27880 : a<27880
          ·
            exact List.all_eq_true.mp reliefangleedge27860 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27920 : a<27920
          ·
            exact List.all_eq_true.mp reliefangleedge27900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s28000 : a<28000
      ·
        by_cases s27960 : a<27960
        ·
          exact List.all_eq_true.mp reliefangleedge27940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s27980 : a<27980
          ·
            exact List.all_eq_true.mp reliefangleedge27960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge27980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s28040 : a<28040
        ·
          by_cases s28020 : a<28020
          ·
            exact List.all_eq_true.mp reliefangleedge28000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s28060 : a<28060
          ·
            exact List.all_eq_true.mp reliefangleedge28040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleedge28060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
