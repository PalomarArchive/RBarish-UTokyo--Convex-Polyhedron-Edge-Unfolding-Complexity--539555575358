module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntryShape
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefentrybounds25200 : (List.range' 25200 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds25350 : (List.range' 25350 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds25500 : (List.range' 25500 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds25650 : (List.range' 25650 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds25800 : (List.range' 25800 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds25950 : (List.range' 25950 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds26100 : (List.range' 26100 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds26250 : (List.range' 26250 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds26400 : (List.range' 26400 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds26550 : (List.range' 26550 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds26700 : (List.range' 26700 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds26850 : (List.range' 26850 150).all entryShape=true := by decide +kernel
theorem checkRegionReliefEntryBounds14 (a : Nat) (lo : 25200≤a) (hi : a<27000) : entryShape a=true := by
  by_cases s26100 : a<26100
  ·
    by_cases s25650 : a<25650
    ·
      by_cases s25350 : a<25350
      ·
        exact List.all_eq_true.mp reliefentrybounds25200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25500 : a<25500
        ·
          exact List.all_eq_true.mp reliefentrybounds25350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds25500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s25800 : a<25800
      ·
        exact List.all_eq_true.mp reliefentrybounds25650 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s25950 : a<25950
        ·
          exact List.all_eq_true.mp reliefentrybounds25800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds25950 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s26550 : a<26550
    ·
      by_cases s26250 : a<26250
      ·
        exact List.all_eq_true.mp reliefentrybounds26100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26400 : a<26400
        ·
          exact List.all_eq_true.mp reliefentrybounds26250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds26400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s26700 : a<26700
      ·
        exact List.all_eq_true.mp reliefentrybounds26550 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s26850 : a<26850
        ·
          exact List.all_eq_true.mp reliefentrybounds26700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds26850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
