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
theorem reliefstampbinding29760 : (List.range' 29760 40).all stampTest=true := indexed_stamp_range 29760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29800 : (List.range' 29800 40).all stampTest=true := indexed_stamp_range 29800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29840 : (List.range' 29840 40).all stampTest=true := indexed_stamp_range 29840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29880 : (List.range' 29880 40).all stampTest=true := indexed_stamp_range 29880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29920 : (List.range' 29920 40).all stampTest=true := indexed_stamp_range 29920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding29960 : (List.range' 29960 40).all stampTest=true := indexed_stamp_range 29960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30000 : (List.range' 30000 40).all stampTest=true := indexed_stamp_range 30000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30040 : (List.range' 30040 40).all stampTest=true := indexed_stamp_range 30040 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30080 : (List.range' 30080 40).all stampTest=true := indexed_stamp_range 30080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30120 : (List.range' 30120 40).all stampTest=true := indexed_stamp_range 30120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30160 : (List.range' 30160 40).all stampTest=true := indexed_stamp_range 30160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30200 : (List.range' 30200 40).all stampTest=true := indexed_stamp_range 30200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30240 : (List.range' 30240 40).all stampTest=true := indexed_stamp_range 30240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30280 : (List.range' 30280 40).all stampTest=true := indexed_stamp_range 30280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30320 : (List.range' 30320 40).all stampTest=true := indexed_stamp_range 30320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30360 : (List.range' 30360 40).all stampTest=true := indexed_stamp_range 30360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30400 : (List.range' 30400 40).all stampTest=true := indexed_stamp_range 30400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30440 : (List.range' 30440 40).all stampTest=true := indexed_stamp_range 30440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30480 : (List.range' 30480 40).all stampTest=true := indexed_stamp_range 30480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30520 : (List.range' 30520 40).all stampTest=true := indexed_stamp_range 30520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30560 : (List.range' 30560 40).all stampTest=true := indexed_stamp_range 30560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30600 : (List.range' 30600 40).all stampTest=true := indexed_stamp_range 30600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30640 : (List.range' 30640 40).all stampTest=true := indexed_stamp_range 30640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding30680 : (List.range' 30680 40).all stampTest=true := indexed_stamp_range 30680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding31 (a : Nat) (lo : 29760≤a) (hi : a<30720) : stampTest a=true := by
  by_cases s30240 : a<30240
  ·
    by_cases s30000 : a<30000
    ·
      by_cases s29880 : a<29880
      ·
        by_cases s29800 : a<29800
        ·
          exact List.all_eq_true.mp reliefstampbinding29760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29840 : a<29840
          ·
            exact List.all_eq_true.mp reliefstampbinding29800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding29840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s29920 : a<29920
        ·
          exact List.all_eq_true.mp reliefstampbinding29880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s29960 : a<29960
          ·
            exact List.all_eq_true.mp reliefstampbinding29920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding29960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30120 : a<30120
      ·
        by_cases s30040 : a<30040
        ·
          exact List.all_eq_true.mp reliefstampbinding30000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30080 : a<30080
          ·
            exact List.all_eq_true.mp reliefstampbinding30040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding30080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30160 : a<30160
        ·
          exact List.all_eq_true.mp reliefstampbinding30120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30200 : a<30200
          ·
            exact List.all_eq_true.mp reliefstampbinding30160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding30200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s30480 : a<30480
    ·
      by_cases s30360 : a<30360
      ·
        by_cases s30280 : a<30280
        ·
          exact List.all_eq_true.mp reliefstampbinding30240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30320 : a<30320
          ·
            exact List.all_eq_true.mp reliefstampbinding30280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding30320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30400 : a<30400
        ·
          exact List.all_eq_true.mp reliefstampbinding30360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30440 : a<30440
          ·
            exact List.all_eq_true.mp reliefstampbinding30400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding30440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s30600 : a<30600
      ·
        by_cases s30520 : a<30520
        ·
          exact List.all_eq_true.mp reliefstampbinding30480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30560 : a<30560
          ·
            exact List.all_eq_true.mp reliefstampbinding30520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding30560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s30640 : a<30640
        ·
          exact List.all_eq_true.mp reliefstampbinding30600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s30680 : a<30680
          ·
            exact List.all_eq_true.mp reliefstampbinding30640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding30680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
