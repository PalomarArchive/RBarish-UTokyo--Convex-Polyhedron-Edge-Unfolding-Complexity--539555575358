module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntryShape
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefentrybounds21600 : (List.range' 21600 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds21750 : (List.range' 21750 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds21900 : (List.range' 21900 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds22050 : (List.range' 22050 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds22200 : (List.range' 22200 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds22350 : (List.range' 22350 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds22500 : (List.range' 22500 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds22650 : (List.range' 22650 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds22800 : (List.range' 22800 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds22950 : (List.range' 22950 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds23100 : (List.range' 23100 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds23250 : (List.range' 23250 150).all entryShape=true := by decide +kernel
theorem checkRegionReliefEntryBounds12 (a : Nat) (lo : 21600≤a) (hi : a<23400) : entryShape a=true := by
  by_cases s22500 : a<22500
  ·
    by_cases s22050 : a<22050
    ·
      by_cases s21750 : a<21750
      ·
        exact List.all_eq_true.mp reliefentrybounds21600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s21900 : a<21900
        ·
          exact List.all_eq_true.mp reliefentrybounds21750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds21900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s22200 : a<22200
      ·
        exact List.all_eq_true.mp reliefentrybounds22050 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s22350 : a<22350
        ·
          exact List.all_eq_true.mp reliefentrybounds22200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds22350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s22950 : a<22950
    ·
      by_cases s22650 : a<22650
      ·
        exact List.all_eq_true.mp reliefentrybounds22500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s22800 : a<22800
        ·
          exact List.all_eq_true.mp reliefentrybounds22650 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds22800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s23100 : a<23100
      ·
        exact List.all_eq_true.mp reliefentrybounds22950 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s23250 : a<23250
        ·
          exact List.all_eq_true.mp reliefentrybounds23100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds23250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
