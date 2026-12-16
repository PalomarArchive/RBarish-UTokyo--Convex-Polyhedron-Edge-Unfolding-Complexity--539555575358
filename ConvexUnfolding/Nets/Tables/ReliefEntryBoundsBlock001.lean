module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntryShape
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefentrybounds1800 : (List.range' 1800 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds1950 : (List.range' 1950 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds2100 : (List.range' 2100 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds2250 : (List.range' 2250 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds2400 : (List.range' 2400 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds2550 : (List.range' 2550 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds2700 : (List.range' 2700 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds2850 : (List.range' 2850 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds3000 : (List.range' 3000 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds3150 : (List.range' 3150 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds3300 : (List.range' 3300 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds3450 : (List.range' 3450 150).all entryShape=true := by decide +kernel
theorem checkRegionReliefEntryBounds1 (a : Nat) (lo : 1800≤a) (hi : a<3600) : entryShape a=true := by
  by_cases s2700 : a<2700
  ·
    by_cases s2250 : a<2250
    ·
      by_cases s1950 : a<1950
      ·
        exact List.all_eq_true.mp reliefentrybounds1800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2100 : a<2100
        ·
          exact List.all_eq_true.mp reliefentrybounds1950 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds2100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s2400 : a<2400
      ·
        exact List.all_eq_true.mp reliefentrybounds2250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s2550 : a<2550
        ·
          exact List.all_eq_true.mp reliefentrybounds2400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds2550 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s3150 : a<3150
    ·
      by_cases s2850 : a<2850
      ·
        exact List.all_eq_true.mp reliefentrybounds2700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3000 : a<3000
        ·
          exact List.all_eq_true.mp reliefentrybounds2850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds3000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s3300 : a<3300
      ·
        exact List.all_eq_true.mp reliefentrybounds3150 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3450 : a<3450
        ·
          exact List.all_eq_true.mp reliefentrybounds3300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds3450 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
