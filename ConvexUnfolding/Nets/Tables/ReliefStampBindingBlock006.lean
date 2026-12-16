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
theorem reliefstampbinding5760 : (List.range' 5760 40).all stampTest=true := indexed_stamp_range 5760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5800 : (List.range' 5800 40).all stampTest=true := indexed_stamp_range 5800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5840 : (List.range' 5840 40).all stampTest=true := indexed_stamp_range 5840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5880 : (List.range' 5880 40).all stampTest=true := indexed_stamp_range 5880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5920 : (List.range' 5920 40).all stampTest=true := indexed_stamp_range 5920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding5960 : (List.range' 5960 40).all stampTest=true := indexed_stamp_range 5960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6000 : (List.range' 6000 40).all stampTest=true := indexed_stamp_range 6000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6040 : (List.range' 6040 40).all stampTest=true := indexed_stamp_range 6040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6080 : (List.range' 6080 40).all stampTest=true := indexed_stamp_range 6080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6120 : (List.range' 6120 40).all stampTest=true := indexed_stamp_range 6120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6160 : (List.range' 6160 40).all stampTest=true := indexed_stamp_range 6160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6200 : (List.range' 6200 40).all stampTest=true := indexed_stamp_range 6200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6240 : (List.range' 6240 40).all stampTest=true := indexed_stamp_range 6240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6280 : (List.range' 6280 40).all stampTest=true := indexed_stamp_range 6280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6320 : (List.range' 6320 40).all stampTest=true := indexed_stamp_range 6320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6360 : (List.range' 6360 40).all stampTest=true := indexed_stamp_range 6360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6400 : (List.range' 6400 40).all stampTest=true := indexed_stamp_range 6400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6440 : (List.range' 6440 40).all stampTest=true := indexed_stamp_range 6440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6480 : (List.range' 6480 40).all stampTest=true := indexed_stamp_range 6480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6520 : (List.range' 6520 40).all stampTest=true := indexed_stamp_range 6520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6560 : (List.range' 6560 40).all stampTest=true := indexed_stamp_range 6560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6600 : (List.range' 6600 40).all stampTest=true := indexed_stamp_range 6600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6640 : (List.range' 6640 40).all stampTest=true := indexed_stamp_range 6640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding6680 : (List.range' 6680 40).all stampTest=true := indexed_stamp_range 6680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding6 (a : Nat) (lo : 5760≤a) (hi : a<6720) : stampTest a=true := by
  by_cases s6240 : a<6240
  ·
    by_cases s6000 : a<6000
    ·
      by_cases s5880 : a<5880
      ·
        by_cases s5800 : a<5800
        ·
          exact List.all_eq_true.mp reliefstampbinding5760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5840 : a<5840
          ·
            exact List.all_eq_true.mp reliefstampbinding5800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding5840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s5920 : a<5920
        ·
          exact List.all_eq_true.mp reliefstampbinding5880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s5960 : a<5960
          ·
            exact List.all_eq_true.mp reliefstampbinding5920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding5960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6120 : a<6120
      ·
        by_cases s6040 : a<6040
        ·
          exact List.all_eq_true.mp reliefstampbinding6000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6080 : a<6080
          ·
            exact List.all_eq_true.mp reliefstampbinding6040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding6080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6160 : a<6160
        ·
          exact List.all_eq_true.mp reliefstampbinding6120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6200 : a<6200
          ·
            exact List.all_eq_true.mp reliefstampbinding6160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding6200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s6480 : a<6480
    ·
      by_cases s6360 : a<6360
      ·
        by_cases s6280 : a<6280
        ·
          exact List.all_eq_true.mp reliefstampbinding6240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6320 : a<6320
          ·
            exact List.all_eq_true.mp reliefstampbinding6280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding6320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6400 : a<6400
        ·
          exact List.all_eq_true.mp reliefstampbinding6360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6440 : a<6440
          ·
            exact List.all_eq_true.mp reliefstampbinding6400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding6440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s6600 : a<6600
      ·
        by_cases s6520 : a<6520
        ·
          exact List.all_eq_true.mp reliefstampbinding6480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6560 : a<6560
          ·
            exact List.all_eq_true.mp reliefstampbinding6520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding6560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s6640 : a<6640
        ·
          exact List.all_eq_true.mp reliefstampbinding6600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s6680 : a<6680
          ·
            exact List.all_eq_true.mp reliefstampbinding6640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding6680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
