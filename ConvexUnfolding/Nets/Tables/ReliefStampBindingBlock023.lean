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
theorem reliefstampbinding22080 : (List.range' 22080 40).all stampTest=true := indexed_stamp_range 22080 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22120 : (List.range' 22120 40).all stampTest=true := indexed_stamp_range 22120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22160 : (List.range' 22160 40).all stampTest=true := indexed_stamp_range 22160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22200 : (List.range' 22200 40).all stampTest=true := indexed_stamp_range 22200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22240 : (List.range' 22240 40).all stampTest=true := indexed_stamp_range 22240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22280 : (List.range' 22280 40).all stampTest=true := indexed_stamp_range 22280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22320 : (List.range' 22320 40).all stampTest=true := indexed_stamp_range 22320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22360 : (List.range' 22360 40).all stampTest=true := indexed_stamp_range 22360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22400 : (List.range' 22400 40).all stampTest=true := indexed_stamp_range 22400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22440 : (List.range' 22440 40).all stampTest=true := indexed_stamp_range 22440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22480 : (List.range' 22480 40).all stampTest=true := indexed_stamp_range 22480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22520 : (List.range' 22520 40).all stampTest=true := indexed_stamp_range 22520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22560 : (List.range' 22560 40).all stampTest=true := indexed_stamp_range 22560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22600 : (List.range' 22600 40).all stampTest=true := indexed_stamp_range 22600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22640 : (List.range' 22640 40).all stampTest=true := indexed_stamp_range 22640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22680 : (List.range' 22680 40).all stampTest=true := indexed_stamp_range 22680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22720 : (List.range' 22720 40).all stampTest=true := indexed_stamp_range 22720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22760 : (List.range' 22760 40).all stampTest=true := indexed_stamp_range 22760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22800 : (List.range' 22800 40).all stampTest=true := indexed_stamp_range 22800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22840 : (List.range' 22840 40).all stampTest=true := indexed_stamp_range 22840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22880 : (List.range' 22880 40).all stampTest=true := indexed_stamp_range 22880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22920 : (List.range' 22920 40).all stampTest=true := indexed_stamp_range 22920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding22960 : (List.range' 22960 40).all stampTest=true := indexed_stamp_range 22960 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding23000 : (List.range' 23000 40).all stampTest=true := indexed_stamp_range 23000 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding23 (a : Nat) (lo : 22080≤a) (hi : a<23040) : stampTest a=true := by
  by_cases s22560 : a<22560
  ·
    by_cases s22320 : a<22320
    ·
      by_cases s22200 : a<22200
      ·
        by_cases s22120 : a<22120
        ·
          exact List.all_eq_true.mp reliefstampbinding22080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22160 : a<22160
          ·
            exact List.all_eq_true.mp reliefstampbinding22120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding22160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s22240 : a<22240
        ·
          exact List.all_eq_true.mp reliefstampbinding22200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22280 : a<22280
          ·
            exact List.all_eq_true.mp reliefstampbinding22240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding22280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s22440 : a<22440
      ·
        by_cases s22360 : a<22360
        ·
          exact List.all_eq_true.mp reliefstampbinding22320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22400 : a<22400
          ·
            exact List.all_eq_true.mp reliefstampbinding22360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding22400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s22480 : a<22480
        ·
          exact List.all_eq_true.mp reliefstampbinding22440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22520 : a<22520
          ·
            exact List.all_eq_true.mp reliefstampbinding22480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding22520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s22800 : a<22800
    ·
      by_cases s22680 : a<22680
      ·
        by_cases s22600 : a<22600
        ·
          exact List.all_eq_true.mp reliefstampbinding22560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22640 : a<22640
          ·
            exact List.all_eq_true.mp reliefstampbinding22600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding22640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s22720 : a<22720
        ·
          exact List.all_eq_true.mp reliefstampbinding22680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22760 : a<22760
          ·
            exact List.all_eq_true.mp reliefstampbinding22720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding22760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s22920 : a<22920
      ·
        by_cases s22840 : a<22840
        ·
          exact List.all_eq_true.mp reliefstampbinding22800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s22880 : a<22880
          ·
            exact List.all_eq_true.mp reliefstampbinding22840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding22880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s22960 : a<22960
        ·
          exact List.all_eq_true.mp reliefstampbinding22920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s23000 : a<23000
          ·
            exact List.all_eq_true.mp reliefstampbinding22960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding23000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
