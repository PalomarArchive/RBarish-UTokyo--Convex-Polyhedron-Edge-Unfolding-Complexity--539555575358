module
public import ConvexUnfolding.Nets.Tables.ReliefLookupIndex
public import ConvexUnfolding.Nets.Tables.ReliefContactQuickIndex
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem reliefvertexindex32940 : (List.range' 32940 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex32960 : (List.range' 32960 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex32980 : (List.range' 32980 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33000 : (List.range' 33000 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33020 : (List.range' 33020 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33040 : (List.range' 33040 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33060 : (List.range' 33060 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33080 : (List.range' 33080 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33100 : (List.range' 33100 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33120 : (List.range' 33120 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33140 : (List.range' 33140 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33160 : (List.range' 33160 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33180 : (List.range' 33180 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33200 : (List.range' 33200 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33220 : (List.range' 33220 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33240 : (List.range' 33240 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33260 : (List.range' 33260 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33280 : (List.range' 33280 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33300 : (List.range' 33300 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33320 : (List.range' 33320 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33340 : (List.range' 33340 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33360 : (List.range' 33360 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33380 : (List.range' 33380 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33400 : (List.range' 33400 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33420 : (List.range' 33420 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33440 : (List.range' 33440 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
set_option maxRecDepth 20000 in
theorem reliefvertexindex33460 : (List.range' 33460 20).all quickIndex=true := by rw [← Lookup.quickIndexF_eq]; decide +kernel
theorem checkRegionReliefVertexIndex61 (a : Nat) (lo : 32940≤a) (hi : a<33480) : quickIndex a=true := by
  by_cases s33200 : a<33200
  ·
    by_cases s33060 : a<33060
    ·
      by_cases s33000 : a<33000
      ·
        by_cases s32960 : a<32960
        ·
          exact List.all_eq_true.mp reliefvertexindex32940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s32980 : a<32980
          ·
            exact List.all_eq_true.mp reliefvertexindex32960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex32980 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33020 : a<33020
        ·
          exact List.all_eq_true.mp reliefvertexindex33000 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33040 : a<33040
          ·
            exact List.all_eq_true.mp reliefvertexindex33020 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex33040 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33120 : a<33120
      ·
        by_cases s33080 : a<33080
        ·
          exact List.all_eq_true.mp reliefvertexindex33060 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33100 : a<33100
          ·
            exact List.all_eq_true.mp reliefvertexindex33080 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex33100 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33160 : a<33160
        ·
          by_cases s33140 : a<33140
          ·
            exact List.all_eq_true.mp reliefvertexindex33120 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex33140 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33180 : a<33180
          ·
            exact List.all_eq_true.mp reliefvertexindex33160 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex33180 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s33340 : a<33340
    ·
      by_cases s33260 : a<33260
      ·
        by_cases s33220 : a<33220
        ·
          exact List.all_eq_true.mp reliefvertexindex33200 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33240 : a<33240
          ·
            exact List.all_eq_true.mp reliefvertexindex33220 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex33240 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33300 : a<33300
        ·
          by_cases s33280 : a<33280
          ·
            exact List.all_eq_true.mp reliefvertexindex33260 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex33280 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33320 : a<33320
          ·
            exact List.all_eq_true.mp reliefvertexindex33300 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex33320 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s33400 : a<33400
      ·
        by_cases s33360 : a<33360
        ·
          exact List.all_eq_true.mp reliefvertexindex33340 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33380 : a<33380
          ·
            exact List.all_eq_true.mp reliefvertexindex33360 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex33380 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s33440 : a<33440
        ·
          by_cases s33420 : a<33420
          ·
            exact List.all_eq_true.mp reliefvertexindex33400 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex33420 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          by_cases s33460 : a<33460
          ·
            exact List.all_eq_true.mp reliefvertexindex33440 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
          ·
            exact List.all_eq_true.mp reliefvertexindex33460 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
