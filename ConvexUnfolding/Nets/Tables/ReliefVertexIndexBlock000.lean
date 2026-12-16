module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickIndex
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefvertexindex0 : (List.range' 0 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex20 : (List.range' 20 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex40 : (List.range' 40 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex60 : (List.range' 60 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex80 : (List.range' 80 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex100 : (List.range' 100 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex120 : (List.range' 120 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex140 : (List.range' 140 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex160 : (List.range' 160 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex180 : (List.range' 180 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex200 : (List.range' 200 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex220 : (List.range' 220 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex240 : (List.range' 240 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex260 : (List.range' 260 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex280 : (List.range' 280 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex300 : (List.range' 300 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex320 : (List.range' 320 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex340 : (List.range' 340 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex360 : (List.range' 360 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex380 : (List.range' 380 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex400 : (List.range' 400 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex420 : (List.range' 420 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex440 : (List.range' 440 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex460 : (List.range' 460 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex480 : (List.range' 480 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex500 : (List.range' 500 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex520 : (List.range' 520 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
theorem checkRegionReliefVertexIndex0 (a : Nat) (lo : 0≤a) (hi : a<540) : quickIndex a=true := by
  by_cases s260 : a<260
  ·
    by_cases s120 : a<120
    ·
      by_cases s60 : a<60
      ·
        by_cases s20 : a<20
        ·
          exact List.all_eq_true.mp reliefvertexindex0 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s40 : a<40
          ·
            exact List.all_eq_true.mp reliefvertexindex20 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex40 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s80 : a<80
        ·
          exact List.all_eq_true.mp reliefvertexindex60 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s100 : a<100
          ·
            exact List.all_eq_true.mp reliefvertexindex80 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s180 : a<180
      ·
        by_cases s140 : a<140
        ·
          exact List.all_eq_true.mp reliefvertexindex120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s160 : a<160
          ·
            exact List.all_eq_true.mp reliefvertexindex140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s220 : a<220
        ·
          by_cases s200 : a<200
          ·
            exact List.all_eq_true.mp reliefvertexindex180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s240 : a<240
          ·
            exact List.all_eq_true.mp reliefvertexindex220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s400 : a<400
    ·
      by_cases s320 : a<320
      ·
        by_cases s280 : a<280
        ·
          exact List.all_eq_true.mp reliefvertexindex260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s300 : a<300
          ·
            exact List.all_eq_true.mp reliefvertexindex280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s360 : a<360
        ·
          by_cases s340 : a<340
          ·
            exact List.all_eq_true.mp reliefvertexindex320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s380 : a<380
          ·
            exact List.all_eq_true.mp reliefvertexindex360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s460 : a<460
      ·
        by_cases s420 : a<420
        ·
          exact List.all_eq_true.mp reliefvertexindex400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s440 : a<440
          ·
            exact List.all_eq_true.mp reliefvertexindex420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s500 : a<500
        ·
          by_cases s480 : a<480
          ·
            exact List.all_eq_true.mp reliefvertexindex460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex480 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s520 : a<520
          ·
            exact List.all_eq_true.mp reliefvertexindex500 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex520 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
