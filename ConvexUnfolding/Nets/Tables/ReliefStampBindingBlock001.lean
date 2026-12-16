module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefIndexedCorners
public import ConvexUnfolding.Nets.Tables.ReliefContactKeyWords
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefstampbinding960 : (List.range' 960 40).all stampTest=true := indexed_stamp_range 960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1000 : (List.range' 1000 40).all stampTest=true := indexed_stamp_range 1000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1040 : (List.range' 1040 40).all stampTest=true := indexed_stamp_range 1040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1080 : (List.range' 1080 40).all stampTest=true := indexed_stamp_range 1080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1120 : (List.range' 1120 40).all stampTest=true := indexed_stamp_range 1120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1160 : (List.range' 1160 40).all stampTest=true := indexed_stamp_range 1160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1200 : (List.range' 1200 40).all stampTest=true := indexed_stamp_range 1200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1240 : (List.range' 1240 40).all stampTest=true := indexed_stamp_range 1240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1280 : (List.range' 1280 40).all stampTest=true := indexed_stamp_range 1280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1320 : (List.range' 1320 40).all stampTest=true := indexed_stamp_range 1320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1360 : (List.range' 1360 40).all stampTest=true := indexed_stamp_range 1360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1400 : (List.range' 1400 40).all stampTest=true := indexed_stamp_range 1400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1440 : (List.range' 1440 40).all stampTest=true := indexed_stamp_range 1440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1480 : (List.range' 1480 40).all stampTest=true := indexed_stamp_range 1480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1520 : (List.range' 1520 40).all stampTest=true := indexed_stamp_range 1520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1560 : (List.range' 1560 40).all stampTest=true := indexed_stamp_range 1560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1600 : (List.range' 1600 40).all stampTest=true := indexed_stamp_range 1600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1640 : (List.range' 1640 40).all stampTest=true := indexed_stamp_range 1640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1680 : (List.range' 1680 40).all stampTest=true := indexed_stamp_range 1680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1720 : (List.range' 1720 40).all stampTest=true := indexed_stamp_range 1720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1760 : (List.range' 1760 40).all stampTest=true := indexed_stamp_range 1760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1800 : (List.range' 1800 40).all stampTest=true := indexed_stamp_range 1800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1840 : (List.range' 1840 40).all stampTest=true := indexed_stamp_range 1840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding1880 : (List.range' 1880 40).all stampTest=true := indexed_stamp_range 1880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding1 (a : Nat) (lo : 960≤a) (hi : a<1920) : stampTest a=true := by
  by_cases s1440 : a<1440
  ·
    by_cases s1200 : a<1200
    ·
      by_cases s1080 : a<1080
      ·
        by_cases s1000 : a<1000
        ·
          exact List.all_eq_true.mp reliefstampbinding960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1040 : a<1040
          ·
            exact List.all_eq_true.mp reliefstampbinding1000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding1040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1120 : a<1120
        ·
          exact List.all_eq_true.mp reliefstampbinding1080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1160 : a<1160
          ·
            exact List.all_eq_true.mp reliefstampbinding1120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding1160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1320 : a<1320
      ·
        by_cases s1240 : a<1240
        ·
          exact List.all_eq_true.mp reliefstampbinding1200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1280 : a<1280
          ·
            exact List.all_eq_true.mp reliefstampbinding1240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding1280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1360 : a<1360
        ·
          exact List.all_eq_true.mp reliefstampbinding1320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1400 : a<1400
          ·
            exact List.all_eq_true.mp reliefstampbinding1360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding1400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s1680 : a<1680
    ·
      by_cases s1560 : a<1560
      ·
        by_cases s1480 : a<1480
        ·
          exact List.all_eq_true.mp reliefstampbinding1440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1520 : a<1520
          ·
            exact List.all_eq_true.mp reliefstampbinding1480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding1520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1600 : a<1600
        ·
          exact List.all_eq_true.mp reliefstampbinding1560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1640 : a<1640
          ·
            exact List.all_eq_true.mp reliefstampbinding1600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding1640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s1800 : a<1800
      ·
        by_cases s1720 : a<1720
        ·
          exact List.all_eq_true.mp reliefstampbinding1680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1760 : a<1760
          ·
            exact List.all_eq_true.mp reliefstampbinding1720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding1760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s1840 : a<1840
        ·
          exact List.all_eq_true.mp reliefstampbinding1800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s1880 : a<1880
          ·
            exact List.all_eq_true.mp reliefstampbinding1840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding1880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
