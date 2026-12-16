module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntryShape
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefentrybounds9000 : (List.range' 9000 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds9150 : (List.range' 9150 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds9300 : (List.range' 9300 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds9450 : (List.range' 9450 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds9600 : (List.range' 9600 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds9750 : (List.range' 9750 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds9900 : (List.range' 9900 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds10050 : (List.range' 10050 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds10200 : (List.range' 10200 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds10350 : (List.range' 10350 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds10500 : (List.range' 10500 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds10650 : (List.range' 10650 150).all entryShape=true := by decide +kernel
theorem checkRegionReliefEntryBounds5 (a : Nat) (lo : 9000≤a) (hi : a<10800) : entryShape a=true := by
  by_cases s9900 : a<9900
  ·
    by_cases s9450 : a<9450
    ·
      by_cases s9150 : a<9150
      ·
        exact List.all_eq_true.mp reliefentrybounds9000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s9300 : a<9300
        ·
          exact List.all_eq_true.mp reliefentrybounds9150 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds9300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s9600 : a<9600
      ·
        exact List.all_eq_true.mp reliefentrybounds9450 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s9750 : a<9750
        ·
          exact List.all_eq_true.mp reliefentrybounds9600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds9750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s10350 : a<10350
    ·
      by_cases s10050 : a<10050
      ·
        exact List.all_eq_true.mp reliefentrybounds9900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s10200 : a<10200
        ·
          exact List.all_eq_true.mp reliefentrybounds10050 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds10200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s10500 : a<10500
      ·
        exact List.all_eq_true.mp reliefentrybounds10350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s10650 : a<10650
        ·
          exact List.all_eq_true.mp reliefentrybounds10500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds10650 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
