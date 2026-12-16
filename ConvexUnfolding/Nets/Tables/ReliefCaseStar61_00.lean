module
public import ConvexUnfolding.Nets.Tables.ReliefLookupPair
public import ConvexUnfolding.Nets.Tables.ReliefContactCoverageCheck
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Finite checks on fixed chart and corner indices
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding
set_option maxRecDepth 20000 in
theorem coverRun32940 : (List.range' 32940 6).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem coverRun32946 : (List.range' 32946 2).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem coverRun32948 : (List.range' 32948 2).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem coverRun32950 : (List.range' 32950 3).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem coverRun32953 : (List.range' 32953 3).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem coverRun32956 : (List.range' 32956 4).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem coverRun32960 : (List.range' 32960 4).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem coverRun32964 : (List.range' 32964 3).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem coverRun32967 : (List.range' 32967 2).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem coverRun32969 : (List.range' 32969 4).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem coverRun32973 : (List.range' 32973 3).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem coverRun32976 : (List.range' 32976 3).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
set_option maxRecDepth 20000 in
theorem coverRun32979 : (List.range' 32979 3).all checkCoverage=true := by rw [← Lookup.coverageF_check]; decide +kernel
theorem coverageStar61_0 (a : Nat) (lo : 32940≤a) (hi : a<32982) : checkCoverage a=true := by
  by_cases s32960 : a<32960
  ·
    by_cases s32950 : a<32950
    ·
      by_cases s32946 : a<32946
      ·
        exact List.all_eq_true.mp coverRun32940 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32948 : a<32948
        ·
          exact List.all_eq_true.mp coverRun32946 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32948 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32953 : a<32953
      ·
        exact List.all_eq_true.mp coverRun32950 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32956 : a<32956
        ·
          exact List.all_eq_true.mp coverRun32953 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32956 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
  ·
    by_cases s32969 : a<32969
    ·
      by_cases s32964 : a<32964
      ·
        exact List.all_eq_true.mp coverRun32960 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32967 : a<32967
        ·
          exact List.all_eq_true.mp coverRun32964 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32967 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
    ·
      by_cases s32976 : a<32976
      ·
        by_cases s32973 : a<32973
        ·
          exact List.all_eq_true.mp coverRun32969 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32973 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
      ·
        by_cases s32979 : a<32979
        ·
          exact List.all_eq_true.mp coverRun32976 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
        ·
          exact List.all_eq_true.mp coverRun32979 a (List.mem_range'_1.mpr ⟨by omega,by omega⟩)
end ConvexUnfolding.SectionK.ReliefPackets.Winding
