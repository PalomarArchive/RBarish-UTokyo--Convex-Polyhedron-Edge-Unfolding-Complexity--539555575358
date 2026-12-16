module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntryShape
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefentrybounds5400 : (List.range' 5400 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds5550 : (List.range' 5550 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds5700 : (List.range' 5700 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds5850 : (List.range' 5850 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds6000 : (List.range' 6000 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds6150 : (List.range' 6150 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds6300 : (List.range' 6300 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds6450 : (List.range' 6450 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds6600 : (List.range' 6600 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds6750 : (List.range' 6750 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds6900 : (List.range' 6900 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds7050 : (List.range' 7050 150).all entryShape=true := by decide +kernel
theorem checkRegionReliefEntryBounds3 (a : Nat) (lo : 5400≤a) (hi : a<7200) : entryShape a=true := by
  by_cases s6300 : a<6300
  ·
    by_cases s5850 : a<5850
    ·
      by_cases s5550 : a<5550
      ·
        exact List.all_eq_true.mp reliefentrybounds5400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5700 : a<5700
        ·
          exact List.all_eq_true.mp reliefentrybounds5550 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds5700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6000 : a<6000
      ·
        exact List.all_eq_true.mp reliefentrybounds5850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6150 : a<6150
        ·
          exact List.all_eq_true.mp reliefentrybounds6000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds6150 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s6750 : a<6750
    ·
      by_cases s6450 : a<6450
      ·
        exact List.all_eq_true.mp reliefentrybounds6300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6600 : a<6600
        ·
          exact List.all_eq_true.mp reliefentrybounds6450 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds6600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6900 : a<6900
      ·
        exact List.all_eq_true.mp reliefentrybounds6750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7050 : a<7050
        ·
          exact List.all_eq_true.mp reliefentrybounds6900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds7050 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
