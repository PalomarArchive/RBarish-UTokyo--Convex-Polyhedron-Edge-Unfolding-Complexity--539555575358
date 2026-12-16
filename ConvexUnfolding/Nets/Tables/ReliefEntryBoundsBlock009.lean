module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntryShape
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefentrybounds16200 : (List.range' 16200 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds16350 : (List.range' 16350 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds16500 : (List.range' 16500 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds16650 : (List.range' 16650 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds16800 : (List.range' 16800 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds16950 : (List.range' 16950 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds17100 : (List.range' 17100 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds17250 : (List.range' 17250 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds17400 : (List.range' 17400 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds17550 : (List.range' 17550 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds17700 : (List.range' 17700 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds17850 : (List.range' 17850 150).all entryShape=true := by decide +kernel
theorem checkRegionReliefEntryBounds9 (a : Nat) (lo : 16200≤a) (hi : a<18000) : entryShape a=true := by
  by_cases s17100 : a<17100
  ·
    by_cases s16650 : a<16650
    ·
      by_cases s16350 : a<16350
      ·
        exact List.all_eq_true.mp reliefentrybounds16200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16500 : a<16500
        ·
          exact List.all_eq_true.mp reliefentrybounds16350 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds16500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s16800 : a<16800
      ·
        exact List.all_eq_true.mp reliefentrybounds16650 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s16950 : a<16950
        ·
          exact List.all_eq_true.mp reliefentrybounds16800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds16950 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s17550 : a<17550
    ·
      by_cases s17250 : a<17250
      ·
        exact List.all_eq_true.mp reliefentrybounds17100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s17400 : a<17400
        ·
          exact List.all_eq_true.mp reliefentrybounds17250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds17400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s17700 : a<17700
      ·
        exact List.all_eq_true.mp reliefentrybounds17550 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s17850 : a<17850
        ·
          exact List.all_eq_true.mp reliefentrybounds17700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds17850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
