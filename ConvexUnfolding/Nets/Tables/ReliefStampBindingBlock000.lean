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
theorem reliefstampbinding0 : (List.range' 0 40).all stampTest=true := indexed_stamp_range 0 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding40 : (List.range' 40 40).all stampTest=true := indexed_stamp_range 40 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding80 : (List.range' 80 40).all stampTest=true := indexed_stamp_range 80 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding120 : (List.range' 120 40).all stampTest=true := indexed_stamp_range 120 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding160 : (List.range' 160 40).all stampTest=true := indexed_stamp_range 160 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding200 : (List.range' 200 40).all stampTest=true := indexed_stamp_range 200 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding240 : (List.range' 240 40).all stampTest=true := indexed_stamp_range 240 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding280 : (List.range' 280 40).all stampTest=true := indexed_stamp_range 280 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding320 : (List.range' 320 40).all stampTest=true := indexed_stamp_range 320 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding360 : (List.range' 360 40).all stampTest=true := indexed_stamp_range 360 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding400 : (List.range' 400 40).all stampTest=true := indexed_stamp_range 400 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding440 : (List.range' 440 40).all stampTest=true := indexed_stamp_range 440 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding480 : (List.range' 480 40).all stampTest=true := indexed_stamp_range 480 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding520 : (List.range' 520 40).all stampTest=true := indexed_stamp_range 520 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding560 : (List.range' 560 40).all stampTest=true := indexed_stamp_range 560 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding600 : (List.range' 600 40).all stampTest=true := indexed_stamp_range 600 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding640 : (List.range' 640 40).all stampTest=true := indexed_stamp_range 640 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding680 : (List.range' 680 40).all stampTest=true := indexed_stamp_range 680 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding720 : (List.range' 720 40).all stampTest=true := indexed_stamp_range 720 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding760 : (List.range' 760 40).all stampTest=true := indexed_stamp_range 760 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding800 : (List.range' 800 40).all stampTest=true := indexed_stamp_range 800 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding840 : (List.range' 840 40).all stampTest=true := indexed_stamp_range 840 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding880 : (List.range' 880 40).all stampTest=true := indexed_stamp_range 880 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
set_option maxRecDepth 20000 in
theorem reliefstampbinding920 : (List.range' 920 40).all stampTest=true := indexed_stamp_range 920 40 (by rw [← Lookup.stampF_indexed]; decide +kernel)
theorem checkRegionReliefStampBinding0 (a : Nat) (lo : 0≤a) (hi : a<960) : stampTest a=true := by
  by_cases s480 : a<480
  ·
    by_cases s240 : a<240
    ·
      by_cases s120 : a<120
      ·
        by_cases s40 : a<40
        ·
          exact List.all_eq_true.mp reliefstampbinding0 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s80 : a<80
          ·
            exact List.all_eq_true.mp reliefstampbinding40 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding80 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s160 : a<160
        ·
          exact List.all_eq_true.mp reliefstampbinding120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s200 : a<200
          ·
            exact List.all_eq_true.mp reliefstampbinding160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s360 : a<360
      ·
        by_cases s280 : a<280
        ·
          exact List.all_eq_true.mp reliefstampbinding240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s320 : a<320
          ·
            exact List.all_eq_true.mp reliefstampbinding280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s400 : a<400
        ·
          exact List.all_eq_true.mp reliefstampbinding360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s440 : a<440
          ·
            exact List.all_eq_true.mp reliefstampbinding400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s720 : a<720
    ·
      by_cases s600 : a<600
      ·
        by_cases s520 : a<520
        ·
          exact List.all_eq_true.mp reliefstampbinding480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s560 : a<560
          ·
            exact List.all_eq_true.mp reliefstampbinding520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding560 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s640 : a<640
        ·
          exact List.all_eq_true.mp reliefstampbinding600 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s680 : a<680
          ·
            exact List.all_eq_true.mp reliefstampbinding640 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding680 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s840 : a<840
      ·
        by_cases s760 : a<760
        ·
          exact List.all_eq_true.mp reliefstampbinding720 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s800 : a<800
          ·
            exact List.all_eq_true.mp reliefstampbinding760 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding800 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s880 : a<880
        ·
          exact List.all_eq_true.mp reliefstampbinding840 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s920 : a<920
          ·
            exact List.all_eq_true.mp reliefstampbinding880 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefstampbinding920 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
