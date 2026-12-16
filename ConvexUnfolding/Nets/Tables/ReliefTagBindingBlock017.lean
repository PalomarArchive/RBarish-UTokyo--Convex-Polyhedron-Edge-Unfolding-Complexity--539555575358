module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickTag
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem relieftagbinding12750 : (List.range' 12750 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12774 : (List.range' 12774 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12798 : (List.range' 12798 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12822 : (List.range' 12822 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12846 : (List.range' 12846 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12870 : (List.range' 12870 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12894 : (List.range' 12894 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12918 : (List.range' 12918 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12942 : (List.range' 12942 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12966 : (List.range' 12966 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding12990 : (List.range' 12990 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13014 : (List.range' 13014 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13038 : (List.range' 13038 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13062 : (List.range' 13062 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13086 : (List.range' 13086 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13110 : (List.range' 13110 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13134 : (List.range' 13134 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13158 : (List.range' 13158 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13182 : (List.range' 13182 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13206 : (List.range' 13206 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13230 : (List.range' 13230 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13254 : (List.range' 13254 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13278 : (List.range' 13278 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13302 : (List.range' 13302 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13326 : (List.range' 13326 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13350 : (List.range' 13350 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13374 : (List.range' 13374 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13398 : (List.range' 13398 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13422 : (List.range' 13422 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13446 : (List.range' 13446 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13470 : (List.range' 13470 24).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem relieftagbinding13494 : (List.range' 13494 6).all quickTagTest=true := by rw [← Lookup.tagF_eq]; decide +kernel
theorem checkRegionReliefTagBinding17 (a : Nat) (lo : 12750≤a) (hi : a<13500) : quickTagTest a=true := by
  by_cases s13134 : a<13134
  ·
    by_cases s12942 : a<12942
    ·
      by_cases s12846 : a<12846
      ·
        by_cases s12798 : a<12798
        ·
          by_cases s12774 : a<12774
          ·
            exact List.all_eq_true.mp relieftagbinding12750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12774 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12822 : a<12822
          ·
            exact List.all_eq_true.mp relieftagbinding12798 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12822 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12894 : a<12894
        ·
          by_cases s12870 : a<12870
          ·
            exact List.all_eq_true.mp relieftagbinding12846 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12870 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s12918 : a<12918
          ·
            exact List.all_eq_true.mp relieftagbinding12894 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12918 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13038 : a<13038
      ·
        by_cases s12990 : a<12990
        ·
          by_cases s12966 : a<12966
          ·
            exact List.all_eq_true.mp relieftagbinding12942 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding12966 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13014 : a<13014
          ·
            exact List.all_eq_true.mp relieftagbinding12990 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13014 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13086 : a<13086
        ·
          by_cases s13062 : a<13062
          ·
            exact List.all_eq_true.mp relieftagbinding13038 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13062 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13110 : a<13110
          ·
            exact List.all_eq_true.mp relieftagbinding13086 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13110 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s13326 : a<13326
    ·
      by_cases s13230 : a<13230
      ·
        by_cases s13182 : a<13182
        ·
          by_cases s13158 : a<13158
          ·
            exact List.all_eq_true.mp relieftagbinding13134 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13158 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13206 : a<13206
          ·
            exact List.all_eq_true.mp relieftagbinding13182 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13206 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13278 : a<13278
        ·
          by_cases s13254 : a<13254
          ·
            exact List.all_eq_true.mp relieftagbinding13230 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13254 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13302 : a<13302
          ·
            exact List.all_eq_true.mp relieftagbinding13278 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13302 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s13422 : a<13422
      ·
        by_cases s13374 : a<13374
        ·
          by_cases s13350 : a<13350
          ·
            exact List.all_eq_true.mp relieftagbinding13326 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13398 : a<13398
          ·
            exact List.all_eq_true.mp relieftagbinding13374 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13398 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s13470 : a<13470
        ·
          by_cases s13446 : a<13446
          ·
            exact List.all_eq_true.mp relieftagbinding13422 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13446 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s13494 : a<13494
          ·
            exact List.all_eq_true.mp relieftagbinding13470 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp relieftagbinding13494 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
