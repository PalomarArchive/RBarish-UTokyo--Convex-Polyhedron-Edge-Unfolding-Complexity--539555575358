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
theorem reliefstampbinding4800 : (List.range' 4800 40).all stampTest=true := indexed_stamp_range 4800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4840 : (List.range' 4840 40).all stampTest=true := indexed_stamp_range 4840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4880 : (List.range' 4880 40).all stampTest=true := indexed_stamp_range 4880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4920 : (List.range' 4920 40).all stampTest=true := indexed_stamp_range 4920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4960 : (List.range' 4960 40).all stampTest=true := indexed_stamp_range 4960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5000 : (List.range' 5000 40).all stampTest=true := indexed_stamp_range 5000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5040 : (List.range' 5040 40).all stampTest=true := indexed_stamp_range 5040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5080 : (List.range' 5080 40).all stampTest=true := indexed_stamp_range 5080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5120 : (List.range' 5120 40).all stampTest=true := indexed_stamp_range 5120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5160 : (List.range' 5160 40).all stampTest=true := indexed_stamp_range 5160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5200 : (List.range' 5200 40).all stampTest=true := indexed_stamp_range 5200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5240 : (List.range' 5240 40).all stampTest=true := indexed_stamp_range 5240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5280 : (List.range' 5280 40).all stampTest=true := indexed_stamp_range 5280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5320 : (List.range' 5320 40).all stampTest=true := indexed_stamp_range 5320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5360 : (List.range' 5360 40).all stampTest=true := indexed_stamp_range 5360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5400 : (List.range' 5400 40).all stampTest=true := indexed_stamp_range 5400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5440 : (List.range' 5440 40).all stampTest=true := indexed_stamp_range 5440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5480 : (List.range' 5480 40).all stampTest=true := indexed_stamp_range 5480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5520 : (List.range' 5520 40).all stampTest=true := indexed_stamp_range 5520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5560 : (List.range' 5560 40).all stampTest=true := indexed_stamp_range 5560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5600 : (List.range' 5600 40).all stampTest=true := indexed_stamp_range 5600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5640 : (List.range' 5640 40).all stampTest=true := indexed_stamp_range 5640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5680 : (List.range' 5680 40).all stampTest=true := indexed_stamp_range 5680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5720 : (List.range' 5720 40).all stampTest=true := indexed_stamp_range 5720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding5 (a : Nat) (lo : 4800≤a) (hi : a<5760) : stampTest a=true := by
  by_cases s5280 : a<5280
  ·
    by_cases s5040 : a<5040
    ·
      by_cases s4920 : a<4920
      ·
        by_cases s4840 : a<4840
        ·
          exact List.all_eq_true.mp reliefstampbinding4800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4880 : a<4880
          ·
            exact List.all_eq_true.mp reliefstampbinding4840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding4880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4960 : a<4960
        ·
          exact List.all_eq_true.mp reliefstampbinding4920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5000 : a<5000
          ·
            exact List.all_eq_true.mp reliefstampbinding4960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding5000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5160 : a<5160
      ·
        by_cases s5080 : a<5080
        ·
          exact List.all_eq_true.mp reliefstampbinding5040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5120 : a<5120
          ·
            exact List.all_eq_true.mp reliefstampbinding5080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding5120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5200 : a<5200
        ·
          exact List.all_eq_true.mp reliefstampbinding5160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5240 : a<5240
          ·
            exact List.all_eq_true.mp reliefstampbinding5200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding5240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s5520 : a<5520
    ·
      by_cases s5400 : a<5400
      ·
        by_cases s5320 : a<5320
        ·
          exact List.all_eq_true.mp reliefstampbinding5280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5360 : a<5360
          ·
            exact List.all_eq_true.mp reliefstampbinding5320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding5360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5440 : a<5440
        ·
          exact List.all_eq_true.mp reliefstampbinding5400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5480 : a<5480
          ·
            exact List.all_eq_true.mp reliefstampbinding5440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding5480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s5640 : a<5640
      ·
        by_cases s5560 : a<5560
        ·
          exact List.all_eq_true.mp reliefstampbinding5520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5600 : a<5600
          ·
            exact List.all_eq_true.mp reliefstampbinding5560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding5600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5680 : a<5680
        ·
          exact List.all_eq_true.mp reliefstampbinding5640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5720 : a<5720
          ·
            exact List.all_eq_true.mp reliefstampbinding5680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding5720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
