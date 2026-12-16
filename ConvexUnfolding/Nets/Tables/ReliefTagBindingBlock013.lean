module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding9750 : (List.range' 9750 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9774 : (List.range' 9774 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9798 : (List.range' 9798 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9822 : (List.range' 9822 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9846 : (List.range' 9846 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9870 : (List.range' 9870 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9894 : (List.range' 9894 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9918 : (List.range' 9918 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9942 : (List.range' 9942 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9966 : (List.range' 9966 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding9990 : (List.range' 9990 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10014 : (List.range' 10014 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10038 : (List.range' 10038 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10062 : (List.range' 10062 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10086 : (List.range' 10086 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10110 : (List.range' 10110 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10134 : (List.range' 10134 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10158 : (List.range' 10158 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10182 : (List.range' 10182 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10206 : (List.range' 10206 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10230 : (List.range' 10230 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10254 : (List.range' 10254 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10278 : (List.range' 10278 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10302 : (List.range' 10302 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10326 : (List.range' 10326 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10350 : (List.range' 10350 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10374 : (List.range' 10374 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10398 : (List.range' 10398 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10422 : (List.range' 10422 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10446 : (List.range' 10446 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10470 : (List.range' 10470 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding10494 : (List.range' 10494 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding13 (a : Nat) (lo : 9750≤a) (hi : a<10500) : quickTagTest a=true := by
  by_cases s10134 : a<10134
  ·
    by_cases s9942 : a<9942
    ·
      by_cases s9846 : a<9846
      ·
        by_cases s9798 : a<9798
        ·
          by_cases s9774 : a<9774
          ·
            exact List.all_eq_true.mp relieftagbinding9750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9774 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9822 : a<9822
          ·
            exact List.all_eq_true.mp relieftagbinding9798 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9822 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s9894 : a<9894
        ·
          by_cases s9870 : a<9870
          ·
            exact List.all_eq_true.mp relieftagbinding9846 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9870 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s9918 : a<9918
          ·
            exact List.all_eq_true.mp relieftagbinding9894 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9918 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s10038 : a<10038
      ·
        by_cases s9990 : a<9990
        ·
          by_cases s9966 : a<9966
          ·
            exact List.all_eq_true.mp relieftagbinding9942 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding9966 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10014 : a<10014
          ·
            exact List.all_eq_true.mp relieftagbinding9990 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10014 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s10086 : a<10086
        ·
          by_cases s10062 : a<10062
          ·
            exact List.all_eq_true.mp relieftagbinding10038 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10062 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10110 : a<10110
          ·
            exact List.all_eq_true.mp relieftagbinding10086 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10110 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s10326 : a<10326
    ·
      by_cases s10230 : a<10230
      ·
        by_cases s10182 : a<10182
        ·
          by_cases s10158 : a<10158
          ·
            exact List.all_eq_true.mp relieftagbinding10134 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10158 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10206 : a<10206
          ·
            exact List.all_eq_true.mp relieftagbinding10182 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10206 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s10278 : a<10278
        ·
          by_cases s10254 : a<10254
          ·
            exact List.all_eq_true.mp relieftagbinding10230 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10254 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10302 : a<10302
          ·
            exact List.all_eq_true.mp relieftagbinding10278 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10302 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s10422 : a<10422
      ·
        by_cases s10374 : a<10374
        ·
          by_cases s10350 : a<10350
          ·
            exact List.all_eq_true.mp relieftagbinding10326 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10398 : a<10398
          ·
            exact List.all_eq_true.mp relieftagbinding10374 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10398 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s10470 : a<10470
        ·
          by_cases s10446 : a<10446
          ·
            exact List.all_eq_true.mp relieftagbinding10422 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10446 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s10494 : a<10494
          ·
            exact List.all_eq_true.mp relieftagbinding10470 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding10494 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
