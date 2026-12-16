module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntryShape
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefentrybounds10800 : (List.range' 10800 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds10950 : (List.range' 10950 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds11100 : (List.range' 11100 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds11250 : (List.range' 11250 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds11400 : (List.range' 11400 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds11550 : (List.range' 11550 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds11700 : (List.range' 11700 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds11850 : (List.range' 11850 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds12000 : (List.range' 12000 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds12150 : (List.range' 12150 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds12300 : (List.range' 12300 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds12450 : (List.range' 12450 150).all entryShape=true := by decide +kernel
theorem checkRegionReliefEntryBounds6 (a : Nat) (lo : 10800≤a) (hi : a<12600) : entryShape a=true := by
  by_cases s11700 : a<11700
  ·
    by_cases s11250 : a<11250
    ·
      by_cases s10950 : a<10950
      ·
        exact List.all_eq_true.mp reliefentrybounds10800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11100 : a<11100
        ·
          exact List.all_eq_true.mp reliefentrybounds10950 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds11100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s11400 : a<11400
      ·
        exact List.all_eq_true.mp reliefentrybounds11250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s11550 : a<11550
        ·
          exact List.all_eq_true.mp reliefentrybounds11400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds11550 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s12150 : a<12150
    ·
      by_cases s11850 : a<11850
      ·
        exact List.all_eq_true.mp reliefentrybounds11700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12000 : a<12000
        ·
          exact List.all_eq_true.mp reliefentrybounds11850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds12000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s12300 : a<12300
      ·
        exact List.all_eq_true.mp reliefentrybounds12150 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s12450 : a<12450
        ·
          exact List.all_eq_true.mp reliefentrybounds12300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds12450 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
