module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding750 : (List.range' 750 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding774 : (List.range' 774 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding798 : (List.range' 798 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding822 : (List.range' 822 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding846 : (List.range' 846 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding870 : (List.range' 870 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding894 : (List.range' 894 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding918 : (List.range' 918 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding942 : (List.range' 942 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding966 : (List.range' 966 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding990 : (List.range' 990 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1014 : (List.range' 1014 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1038 : (List.range' 1038 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1062 : (List.range' 1062 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1086 : (List.range' 1086 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1110 : (List.range' 1110 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1134 : (List.range' 1134 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1158 : (List.range' 1158 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1182 : (List.range' 1182 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1206 : (List.range' 1206 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1230 : (List.range' 1230 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1254 : (List.range' 1254 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1278 : (List.range' 1278 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1302 : (List.range' 1302 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1326 : (List.range' 1326 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1350 : (List.range' 1350 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1374 : (List.range' 1374 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1398 : (List.range' 1398 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1422 : (List.range' 1422 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1446 : (List.range' 1446 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1470 : (List.range' 1470 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding1494 : (List.range' 1494 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding1 (a : Nat) (lo : 750≤a) (hi : a<1500) : quickTagTest a=true := by
  by_cases s1134 : a<1134
  ·
    by_cases s942 : a<942
    ·
      by_cases s846 : a<846
      ·
        by_cases s798 : a<798
        ·
          by_cases s774 : a<774
          ·
            exact List.all_eq_true.mp relieftagbinding750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding774 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s822 : a<822
          ·
            exact List.all_eq_true.mp relieftagbinding798 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding822 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s894 : a<894
        ·
          by_cases s870 : a<870
          ·
            exact List.all_eq_true.mp relieftagbinding846 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding870 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s918 : a<918
          ·
            exact List.all_eq_true.mp relieftagbinding894 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding918 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1038 : a<1038
      ·
        by_cases s990 : a<990
        ·
          by_cases s966 : a<966
          ·
            exact List.all_eq_true.mp relieftagbinding942 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding966 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1014 : a<1014
          ·
            exact List.all_eq_true.mp relieftagbinding990 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1014 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1086 : a<1086
        ·
          by_cases s1062 : a<1062
          ·
            exact List.all_eq_true.mp relieftagbinding1038 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1062 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1110 : a<1110
          ·
            exact List.all_eq_true.mp relieftagbinding1086 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1110 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1326 : a<1326
    ·
      by_cases s1230 : a<1230
      ·
        by_cases s1182 : a<1182
        ·
          by_cases s1158 : a<1158
          ·
            exact List.all_eq_true.mp relieftagbinding1134 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1158 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1206 : a<1206
          ·
            exact List.all_eq_true.mp relieftagbinding1182 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1206 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1278 : a<1278
        ·
          by_cases s1254 : a<1254
          ·
            exact List.all_eq_true.mp relieftagbinding1230 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1254 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1302 : a<1302
          ·
            exact List.all_eq_true.mp relieftagbinding1278 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1302 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1422 : a<1422
      ·
        by_cases s1374 : a<1374
        ·
          by_cases s1350 : a<1350
          ·
            exact List.all_eq_true.mp relieftagbinding1326 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1398 : a<1398
          ·
            exact List.all_eq_true.mp relieftagbinding1374 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1398 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1470 : a<1470
        ·
          by_cases s1446 : a<1446
          ·
            exact List.all_eq_true.mp relieftagbinding1422 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1446 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1494 : a<1494
          ·
            exact List.all_eq_true.mp relieftagbinding1470 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding1494 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
