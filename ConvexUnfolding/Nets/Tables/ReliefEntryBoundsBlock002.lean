module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntryShape
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefentrybounds3600 : (List.range' 3600 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds3750 : (List.range' 3750 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds3900 : (List.range' 3900 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds4050 : (List.range' 4050 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds4200 : (List.range' 4200 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds4350 : (List.range' 4350 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds4500 : (List.range' 4500 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds4650 : (List.range' 4650 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds4800 : (List.range' 4800 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds4950 : (List.range' 4950 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds5100 : (List.range' 5100 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds5250 : (List.range' 5250 150).all entryShape=true := by decide +kernel
theorem checkRegionReliefEntryBounds2 (a : Nat) (lo : 3600≤a) (hi : a<5400) : entryShape a=true := by
  by_cases s4500 : a<4500
  ·
    by_cases s4050 : a<4050
    ·
      by_cases s3750 : a<3750
      ·
        exact List.all_eq_true.mp reliefentrybounds3600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s3900 : a<3900
        ·
          exact List.all_eq_true.mp reliefentrybounds3750 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds3900 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4200 : a<4200
      ·
        exact List.all_eq_true.mp reliefentrybounds4050 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4350 : a<4350
        ·
          exact List.all_eq_true.mp reliefentrybounds4200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds4350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s4950 : a<4950
    ·
      by_cases s4650 : a<4650
      ·
        exact List.all_eq_true.mp reliefentrybounds4500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4800 : a<4800
        ·
          exact List.all_eq_true.mp reliefentrybounds4650 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds4800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5100 : a<5100
      ·
        exact List.all_eq_true.mp reliefentrybounds4950 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5250 : a<5250
        ·
          exact List.all_eq_true.mp reliefentrybounds5100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds5250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
