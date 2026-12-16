module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefAngleGridOrderTest
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefangleorder420 : (List.range' 420 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder440 : (List.range' 440 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder460 : (List.range' 460 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder480 : (List.range' 480 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder500 : (List.range' 500 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder520 : (List.range' 520 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder540 : (List.range' 540 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder560 : (List.range' 560 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder580 : (List.range' 580 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder600 : (List.range' 600 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder620 : (List.range' 620 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder640 : (List.range' 640 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder660 : (List.range' 660 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder680 : (List.range' 680 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder700 : (List.range' 700 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder720 : (List.range' 720 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder740 : (List.range' 740 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder760 : (List.range' 760 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder780 : (List.range' 780 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder800 : (List.range' 800 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefangleorder820 : (List.range' 820 20).all numericOrderCheck=true := by rw [← Lookup.orderCheckF_eq]; decide +kernel
theorem checkRegionReliefAngleOrder1 (a : Nat) (lo : 420≤a) (hi : a<840) : numericOrderCheck a=true := by
  by_cases s620 : a<620
  ·
    by_cases s520 : a<520
    ·
      by_cases s460 : a<460
      ·
        by_cases s440 : a<440
        ·
          exact List.all_eq_true.mp reliefangleorder420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s480 : a<480
        ·
          exact List.all_eq_true.mp reliefangleorder460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s500 : a<500
          ·
            exact List.all_eq_true.mp reliefangleorder480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s560 : a<560
      ·
        by_cases s540 : a<540
        ·
          exact List.all_eq_true.mp reliefangleorder520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s580 : a<580
        ·
          exact List.all_eq_true.mp reliefangleorder560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s600 : a<600
          ·
            exact List.all_eq_true.mp reliefangleorder580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s720 : a<720
    ·
      by_cases s660 : a<660
      ·
        by_cases s640 : a<640
        ·
          exact List.all_eq_true.mp reliefangleorder620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefangleorder640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s680 : a<680
        ·
          exact List.all_eq_true.mp reliefangleorder660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s700 : a<700
          ·
            exact List.all_eq_true.mp reliefangleorder680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s780 : a<780
      ·
        by_cases s740 : a<740
        ·
          exact List.all_eq_true.mp reliefangleorder720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s760 : a<760
          ·
            exact List.all_eq_true.mp reliefangleorder740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s800 : a<800
        ·
          exact List.all_eq_true.mp reliefangleorder780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s820 : a<820
          ·
            exact List.all_eq_true.mp reliefangleorder800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefangleorder820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
