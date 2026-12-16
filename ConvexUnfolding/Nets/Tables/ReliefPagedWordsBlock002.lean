module
public import ConvexUnfolding.Nets.Tables.ReliefLookupFlatCheck
public import ConvexUnfolding.Nets.Tables.ReliefContactPagedData
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefpagedwords640 : (List.range' 640 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords656 : (List.range' 656 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords672 : (List.range' 672 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords688 : (List.range' 688 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords704 : (List.range' 704 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords720 : (List.range' 720 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords736 : (List.range' 736 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords752 : (List.range' 752 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords768 : (List.range' 768 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords784 : (List.range' 784 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords800 : (List.range' 800 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords816 : (List.range' 816 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords832 : (List.range' 832 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords848 : (List.range' 848 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords864 : (List.range' 864 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords880 : (List.range' 880 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords896 : (List.range' 896 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords912 : (List.range' 912 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords928 : (List.range' 928 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefpagedwords944 : (List.range' 944 16).all geometryWordCheck=true := by rw [← Lookup.geometryWordCheckF_eq]; decide +kernel
theorem checkRegionReliefPagedWords2 (a : Nat) (lo : 640≤a) (hi : a<960) : geometryWordCheck a=true := by
  by_cases s800 : a<800
  ·
    by_cases s720 : a<720
    ·
      by_cases s672 : a<672
      ·
        by_cases s656 : a<656
        ·
          exact List.all_eq_true.mp reliefpagedwords640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefpagedwords656 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s688 : a<688
        ·
          exact List.all_eq_true.mp reliefpagedwords672 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s704 : a<704
          ·
            exact List.all_eq_true.mp reliefpagedwords688 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefpagedwords704 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s752 : a<752
      ·
        by_cases s736 : a<736
        ·
          exact List.all_eq_true.mp reliefpagedwords720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefpagedwords736 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s768 : a<768
        ·
          exact List.all_eq_true.mp reliefpagedwords752 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s784 : a<784
          ·
            exact List.all_eq_true.mp reliefpagedwords768 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefpagedwords784 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s880 : a<880
    ·
      by_cases s832 : a<832
      ·
        by_cases s816 : a<816
        ·
          exact List.all_eq_true.mp reliefpagedwords800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefpagedwords816 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s848 : a<848
        ·
          exact List.all_eq_true.mp reliefpagedwords832 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s864 : a<864
          ·
            exact List.all_eq_true.mp reliefpagedwords848 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefpagedwords864 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s912 : a<912
      ·
        by_cases s896 : a<896
        ·
          exact List.all_eq_true.mp reliefpagedwords880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp reliefpagedwords896 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s928 : a<928
        ·
          exact List.all_eq_true.mp reliefpagedwords912 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s944 : a<944
          ·
            exact List.all_eq_true.mp reliefpagedwords928 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefpagedwords944 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
