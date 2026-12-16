module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntryShape
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefentrybounds7200 : (List.range' 7200 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds7350 : (List.range' 7350 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds7500 : (List.range' 7500 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds7650 : (List.range' 7650 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds7800 : (List.range' 7800 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds7950 : (List.range' 7950 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds8100 : (List.range' 8100 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds8250 : (List.range' 8250 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds8400 : (List.range' 8400 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds8550 : (List.range' 8550 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds8700 : (List.range' 8700 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds8850 : (List.range' 8850 150).all entryShape=true := by decide +kernel
theorem checkRegionReliefEntryBounds4 (a : Nat) (lo : 7200≤a) (hi : a<9000) : entryShape a=true := by
  by_cases s8100 : a<8100
  ·
    by_cases s7650 : a<7650
    ·
      by_cases s7350 : a<7350
      ·
        exact List.all_eq_true.mp reliefentrybounds7200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7500 : a<7500
        ·
          exact List.all_eq_true.mp reliefentrybounds7350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds7500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s7800 : a<7800
      ·
        exact List.all_eq_true.mp reliefentrybounds7650 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s7950 : a<7950
        ·
          exact List.all_eq_true.mp reliefentrybounds7800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds7950 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s8550 : a<8550
    ·
      by_cases s8250 : a<8250
      ·
        exact List.all_eq_true.mp reliefentrybounds8100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8400 : a<8400
        ·
          exact List.all_eq_true.mp reliefentrybounds8250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds8400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s8700 : a<8700
      ·
        exact List.all_eq_true.mp reliefentrybounds8550 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s8850 : a<8850
        ·
          exact List.all_eq_true.mp reliefentrybounds8700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds8850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
