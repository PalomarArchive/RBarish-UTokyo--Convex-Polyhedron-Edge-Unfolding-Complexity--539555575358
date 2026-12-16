module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding6750 : (List.range' 6750 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6774 : (List.range' 6774 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6798 : (List.range' 6798 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6822 : (List.range' 6822 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6846 : (List.range' 6846 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6870 : (List.range' 6870 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6894 : (List.range' 6894 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6918 : (List.range' 6918 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6942 : (List.range' 6942 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6966 : (List.range' 6966 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding6990 : (List.range' 6990 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7014 : (List.range' 7014 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7038 : (List.range' 7038 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7062 : (List.range' 7062 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7086 : (List.range' 7086 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7110 : (List.range' 7110 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7134 : (List.range' 7134 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7158 : (List.range' 7158 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7182 : (List.range' 7182 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7206 : (List.range' 7206 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7230 : (List.range' 7230 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7254 : (List.range' 7254 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7278 : (List.range' 7278 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7302 : (List.range' 7302 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7326 : (List.range' 7326 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7350 : (List.range' 7350 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7374 : (List.range' 7374 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7398 : (List.range' 7398 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7422 : (List.range' 7422 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7446 : (List.range' 7446 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7470 : (List.range' 7470 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding7494 : (List.range' 7494 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding9 (a : Nat) (lo : 6750≤a) (hi : a<7500) : quickTagTest a=true := by
  by_cases s7134 : a<7134
  ·
    by_cases s6942 : a<6942
    ·
      by_cases s6846 : a<6846
      ·
        by_cases s6798 : a<6798
        ·
          by_cases s6774 : a<6774
          ·
            exact List.all_eq_true.mp relieftagbinding6750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6774 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6822 : a<6822
          ·
            exact List.all_eq_true.mp relieftagbinding6798 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6822 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6894 : a<6894
        ·
          by_cases s6870 : a<6870
          ·
            exact List.all_eq_true.mp relieftagbinding6846 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6870 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6918 : a<6918
          ·
            exact List.all_eq_true.mp relieftagbinding6894 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6918 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7038 : a<7038
      ·
        by_cases s6990 : a<6990
        ·
          by_cases s6966 : a<6966
          ·
            exact List.all_eq_true.mp relieftagbinding6942 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding6966 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7014 : a<7014
          ·
            exact List.all_eq_true.mp relieftagbinding6990 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7014 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7086 : a<7086
        ·
          by_cases s7062 : a<7062
          ·
            exact List.all_eq_true.mp relieftagbinding7038 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7062 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7110 : a<7110
          ·
            exact List.all_eq_true.mp relieftagbinding7086 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7110 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s7326 : a<7326
    ·
      by_cases s7230 : a<7230
      ·
        by_cases s7182 : a<7182
        ·
          by_cases s7158 : a<7158
          ·
            exact List.all_eq_true.mp relieftagbinding7134 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7158 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7206 : a<7206
          ·
            exact List.all_eq_true.mp relieftagbinding7182 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7206 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7278 : a<7278
        ·
          by_cases s7254 : a<7254
          ·
            exact List.all_eq_true.mp relieftagbinding7230 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7254 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7302 : a<7302
          ·
            exact List.all_eq_true.mp relieftagbinding7278 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7302 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7422 : a<7422
      ·
        by_cases s7374 : a<7374
        ·
          by_cases s7350 : a<7350
          ·
            exact List.all_eq_true.mp relieftagbinding7326 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7398 : a<7398
          ·
            exact List.all_eq_true.mp relieftagbinding7374 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7398 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7470 : a<7470
        ·
          by_cases s7446 : a<7446
          ·
            exact List.all_eq_true.mp relieftagbinding7422 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7446 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s7494 : a<7494
          ·
            exact List.all_eq_true.mp relieftagbinding7470 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding7494 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
