module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding30750 : (List.range' 30750 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30774 : (List.range' 30774 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30798 : (List.range' 30798 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30822 : (List.range' 30822 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30846 : (List.range' 30846 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30870 : (List.range' 30870 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30894 : (List.range' 30894 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30918 : (List.range' 30918 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30942 : (List.range' 30942 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30966 : (List.range' 30966 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding30990 : (List.range' 30990 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31014 : (List.range' 31014 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31038 : (List.range' 31038 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31062 : (List.range' 31062 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31086 : (List.range' 31086 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31110 : (List.range' 31110 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31134 : (List.range' 31134 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31158 : (List.range' 31158 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31182 : (List.range' 31182 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31206 : (List.range' 31206 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31230 : (List.range' 31230 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31254 : (List.range' 31254 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31278 : (List.range' 31278 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31302 : (List.range' 31302 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31326 : (List.range' 31326 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31350 : (List.range' 31350 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31374 : (List.range' 31374 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31398 : (List.range' 31398 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31422 : (List.range' 31422 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31446 : (List.range' 31446 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31470 : (List.range' 31470 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding31494 : (List.range' 31494 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding41 (a : Nat) (lo : 30750≤a) (hi : a<31500) : quickTagTest a=true := by
  by_cases s31134 : a<31134
  ·
    by_cases s30942 : a<30942
    ·
      by_cases s30846 : a<30846
      ·
        by_cases s30798 : a<30798
        ·
          by_cases s30774 : a<30774
          ·
            exact List.all_eq_true.mp relieftagbinding30750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30774 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30822 : a<30822
          ·
            exact List.all_eq_true.mp relieftagbinding30798 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30822 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30894 : a<30894
        ·
          by_cases s30870 : a<30870
          ·
            exact List.all_eq_true.mp relieftagbinding30846 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30870 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30918 : a<30918
          ·
            exact List.all_eq_true.mp relieftagbinding30894 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30918 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31038 : a<31038
      ·
        by_cases s30990 : a<30990
        ·
          by_cases s30966 : a<30966
          ·
            exact List.all_eq_true.mp relieftagbinding30942 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding30966 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31014 : a<31014
          ·
            exact List.all_eq_true.mp relieftagbinding30990 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31014 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31086 : a<31086
        ·
          by_cases s31062 : a<31062
          ·
            exact List.all_eq_true.mp relieftagbinding31038 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31062 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31110 : a<31110
          ·
            exact List.all_eq_true.mp relieftagbinding31086 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31110 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s31326 : a<31326
    ·
      by_cases s31230 : a<31230
      ·
        by_cases s31182 : a<31182
        ·
          by_cases s31158 : a<31158
          ·
            exact List.all_eq_true.mp relieftagbinding31134 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31158 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31206 : a<31206
          ·
            exact List.all_eq_true.mp relieftagbinding31182 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31206 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31278 : a<31278
        ·
          by_cases s31254 : a<31254
          ·
            exact List.all_eq_true.mp relieftagbinding31230 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31254 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31302 : a<31302
          ·
            exact List.all_eq_true.mp relieftagbinding31278 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31302 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s31422 : a<31422
      ·
        by_cases s31374 : a<31374
        ·
          by_cases s31350 : a<31350
          ·
            exact List.all_eq_true.mp relieftagbinding31326 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31398 : a<31398
          ·
            exact List.all_eq_true.mp relieftagbinding31374 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31398 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s31470 : a<31470
        ·
          by_cases s31446 : a<31446
          ·
            exact List.all_eq_true.mp relieftagbinding31422 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31446 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s31494 : a<31494
          ·
            exact List.all_eq_true.mp relieftagbinding31470 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding31494 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
