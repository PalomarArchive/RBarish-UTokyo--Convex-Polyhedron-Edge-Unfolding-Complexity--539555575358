module
public import ConvexUnfolding.Nets.Tables.ReliefContactEntryShape
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefentrybounds28800 : (List.range' 28800 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds28950 : (List.range' 28950 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds29100 : (List.range' 29100 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds29250 : (List.range' 29250 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds29400 : (List.range' 29400 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds29550 : (List.range' 29550 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds29700 : (List.range' 29700 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds29850 : (List.range' 29850 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds30000 : (List.range' 30000 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds30150 : (List.range' 30150 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds30300 : (List.range' 30300 150).all entryShape=true := by decide +kernel
set_option maxRecDepth 20000 in
theorem reliefentrybounds30450 : (List.range' 30450 150).all entryShape=true := by decide +kernel
theorem checkRegionReliefEntryBounds16 (a : Nat) (lo : 28800≤a) (hi : a<30600) : entryShape a=true := by
  by_cases s29700 : a<29700
  ·
    by_cases s29250 : a<29250
    ·
      by_cases s28950 : a<28950
      ·
        exact List.all_eq_true.mp reliefentrybounds28800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29100 : a<29100
        ·
          exact List.all_eq_true.mp reliefentrybounds28950 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds29100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s29400 : a<29400
      ·
        exact List.all_eq_true.mp reliefentrybounds29250 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29550 : a<29550
        ·
          exact List.all_eq_true.mp reliefentrybounds29400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds29550 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s30150 : a<30150
    ·
      by_cases s29850 : a<29850
      ·
        exact List.all_eq_true.mp reliefentrybounds29700 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30000 : a<30000
        ·
          exact List.all_eq_true.mp reliefentrybounds29850 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds30000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30300 : a<30300
      ·
        exact List.all_eq_true.mp reliefentrybounds30150 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30450 : a<30450
        ·
          exact List.all_eq_true.mp reliefentrybounds30300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefentrybounds30450 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
