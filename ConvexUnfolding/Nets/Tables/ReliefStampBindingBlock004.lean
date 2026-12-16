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
theorem reliefstampbinding3840 : (List.range' 3840 40).all stampTest=true := indexed_stamp_range 3840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3880 : (List.range' 3880 40).all stampTest=true := indexed_stamp_range 3880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3920 : (List.range' 3920 40).all stampTest=true := indexed_stamp_range 3920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding3960 : (List.range' 3960 40).all stampTest=true := indexed_stamp_range 3960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4000 : (List.range' 4000 40).all stampTest=true := indexed_stamp_range 4000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4040 : (List.range' 4040 40).all stampTest=true := indexed_stamp_range 4040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4080 : (List.range' 4080 40).all stampTest=true := indexed_stamp_range 4080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4120 : (List.range' 4120 40).all stampTest=true := indexed_stamp_range 4120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4160 : (List.range' 4160 40).all stampTest=true := indexed_stamp_range 4160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4200 : (List.range' 4200 40).all stampTest=true := indexed_stamp_range 4200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4240 : (List.range' 4240 40).all stampTest=true := indexed_stamp_range 4240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4280 : (List.range' 4280 40).all stampTest=true := indexed_stamp_range 4280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4320 : (List.range' 4320 40).all stampTest=true := indexed_stamp_range 4320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4360 : (List.range' 4360 40).all stampTest=true := indexed_stamp_range 4360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4400 : (List.range' 4400 40).all stampTest=true := indexed_stamp_range 4400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4440 : (List.range' 4440 40).all stampTest=true := indexed_stamp_range 4440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4480 : (List.range' 4480 40).all stampTest=true := indexed_stamp_range 4480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4520 : (List.range' 4520 40).all stampTest=true := indexed_stamp_range 4520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4560 : (List.range' 4560 40).all stampTest=true := indexed_stamp_range 4560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4600 : (List.range' 4600 40).all stampTest=true := indexed_stamp_range 4600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4640 : (List.range' 4640 40).all stampTest=true := indexed_stamp_range 4640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4680 : (List.range' 4680 40).all stampTest=true := indexed_stamp_range 4680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4720 : (List.range' 4720 40).all stampTest=true := indexed_stamp_range 4720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding4760 : (List.range' 4760 40).all stampTest=true := indexed_stamp_range 4760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding4 (a : Nat) (lo : 3840≤a) (hi : a<4800) : stampTest a=true := by
  by_cases s4320 : a<4320
  ·
    by_cases s4080 : a<4080
    ·
      by_cases s3960 : a<3960
      ·
        by_cases s3880 : a<3880
        ·
          exact List.all_eq_true.mp reliefstampbinding3840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s3920 : a<3920
          ·
            exact List.all_eq_true.mp reliefstampbinding3880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding3920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4000 : a<4000
        ·
          exact List.all_eq_true.mp reliefstampbinding3960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4040 : a<4040
          ·
            exact List.all_eq_true.mp reliefstampbinding4000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding4040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4200 : a<4200
      ·
        by_cases s4120 : a<4120
        ·
          exact List.all_eq_true.mp reliefstampbinding4080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4160 : a<4160
          ·
            exact List.all_eq_true.mp reliefstampbinding4120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding4160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4240 : a<4240
        ·
          exact List.all_eq_true.mp reliefstampbinding4200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4280 : a<4280
          ·
            exact List.all_eq_true.mp reliefstampbinding4240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding4280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s4560 : a<4560
    ·
      by_cases s4440 : a<4440
      ·
        by_cases s4360 : a<4360
        ·
          exact List.all_eq_true.mp reliefstampbinding4320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4400 : a<4400
          ·
            exact List.all_eq_true.mp reliefstampbinding4360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding4400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4480 : a<4480
        ·
          exact List.all_eq_true.mp reliefstampbinding4440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4520 : a<4520
          ·
            exact List.all_eq_true.mp reliefstampbinding4480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding4520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s4680 : a<4680
      ·
        by_cases s4600 : a<4600
        ·
          exact List.all_eq_true.mp reliefstampbinding4560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4640 : a<4640
          ·
            exact List.all_eq_true.mp reliefstampbinding4600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding4640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s4720 : a<4720
        ·
          exact List.all_eq_true.mp reliefstampbinding4680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s4760 : a<4760
          ·
            exact List.all_eq_true.mp reliefstampbinding4720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding4760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
