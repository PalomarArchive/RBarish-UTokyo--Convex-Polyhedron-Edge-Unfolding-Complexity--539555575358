module
public import ConvexUnfolding.Nets.Tables.ReliefLookupAngle
public import ConvexUnfolding.Nets.Tables.ReliefContactDeltas
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieffacedelta420 : (List.range' 420 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta440 : (List.range' 440 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta460 : (List.range' 460 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta480 : (List.range' 480 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta500 : (List.range' 500 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta520 : (List.range' 520 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta540 : (List.range' 540 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta560 : (List.range' 560 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta580 : (List.range' 580 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta600 : (List.range' 600 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta620 : (List.range' 620 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta640 : (List.range' 640 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta660 : (List.range' 660 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta680 : (List.range' 680 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta700 : (List.range' 700 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta720 : (List.range' 720 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta740 : (List.range' 740 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta760 : (List.range' 760 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta780 : (List.range' 780 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta800 : (List.range' 800 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieffacedelta820 : (List.range' 820 20).all deltaCheck=true := by rw [← Lookup.deltaCheckF_eq]; decide +kernel
theorem checkRegionReliefFaceDelta1 (a : Nat) (lo : 420≤a) (hi : a<840) : deltaCheck a=true := by
  by_cases s620 : a<620
  ·
    by_cases s520 : a<520
    ·
      by_cases s460 : a<460
      ·
        by_cases s440 : a<440
        ·
          exact List.all_eq_true.mp relieffacedelta420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s480 : a<480
        ·
          exact List.all_eq_true.mp relieffacedelta460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s500 : a<500
          ·
            exact List.all_eq_true.mp relieffacedelta480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s560 : a<560
      ·
        by_cases s540 : a<540
        ·
          exact List.all_eq_true.mp relieffacedelta520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta540 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s580 : a<580
        ·
          exact List.all_eq_true.mp relieffacedelta560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s600 : a<600
          ·
            exact List.all_eq_true.mp relieffacedelta580 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s720 : a<720
    ·
      by_cases s660 : a<660
      ·
        by_cases s640 : a<640
        ·
          exact List.all_eq_true.mp relieffacedelta620 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp relieffacedelta640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s680 : a<680
        ·
          exact List.all_eq_true.mp relieffacedelta660 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s700 : a<700
          ·
            exact List.all_eq_true.mp relieffacedelta680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s780 : a<780
      ·
        by_cases s740 : a<740
        ·
          exact List.all_eq_true.mp relieffacedelta720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s760 : a<760
          ·
            exact List.all_eq_true.mp relieffacedelta740 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s800 : a<800
        ·
          exact List.all_eq_true.mp relieffacedelta780 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s820 : a<820
          ·
            exact List.all_eq_true.mp relieffacedelta800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieffacedelta820 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
