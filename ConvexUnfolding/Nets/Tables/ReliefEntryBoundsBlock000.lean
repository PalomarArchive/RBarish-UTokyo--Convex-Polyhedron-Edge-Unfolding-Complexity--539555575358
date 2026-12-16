module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntryShape
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefentrybounds0 : (List.range' 0 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds150 : (List.range' 150 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds300 : (List.range' 300 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds450 : (List.range' 450 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds600 : (List.range' 600 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds750 : (List.range' 750 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds900 : (List.range' 900 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds1050 : (List.range' 1050 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds1200 : (List.range' 1200 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds1350 : (List.range' 1350 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds1500 : (List.range' 1500 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds1650 : (List.range' 1650 150).all entryShape=true := by decide +kernel
theorem checkRegionReliefEntryBounds0 (a : Nat) (lo : 0≤a) (hi : a<1800) : entryShape a=true := by
  by_cases s900 : a<900
  ·
    by_cases s450 : a<450
    ·
      by_cases s150 : a<150
      ·
        exact List.all_eq_true.mp reliefentrybounds0 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s300 : a<300
        ·
          exact List.all_eq_true.mp reliefentrybounds150 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s600 : a<600
      ·
        exact List.all_eq_true.mp reliefentrybounds450 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s750 : a<750
        ·
          exact List.all_eq_true.mp reliefentrybounds600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1350 : a<1350
    ·
      by_cases s1050 : a<1050
      ·
        exact List.all_eq_true.mp reliefentrybounds900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1200 : a<1200
        ·
          exact List.all_eq_true.mp reliefentrybounds1050 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds1200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1500 : a<1500
      ·
        exact List.all_eq_true.mp reliefentrybounds1350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1650 : a<1650
        ·
          exact List.all_eq_true.mp reliefentrybounds1500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds1650 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
