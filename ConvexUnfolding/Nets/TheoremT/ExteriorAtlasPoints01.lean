module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasChecks

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Points 512 through 1023
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_512 : partCheck pointCheck 512 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_576 : partCheck pointCheck 576 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_640 : partCheck pointCheck 640 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_704 : partCheck pointCheck 704 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_768 : partCheck pointCheck 768 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_832 : partCheck pointCheck 832 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_896 : partCheck pointCheck 896 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_960 : partCheck pointCheck 960 64=true := by decide +kernel

theorem pointCheck_from_512 (i : Nat) (hlo : 512≤i) (hhi : i<1024) : pointCheck i=true := by
  by_cases h0 : i<576
  · exact partCheck_at _ _ _ pointCheck_chunk_512 i (by omega) h0
  by_cases h1 : i<640
  · exact partCheck_at _ _ _ pointCheck_chunk_576 i (by omega) h1
  by_cases h2 : i<704
  · exact partCheck_at _ _ _ pointCheck_chunk_640 i (by omega) h2
  by_cases h3 : i<768
  · exact partCheck_at _ _ _ pointCheck_chunk_704 i (by omega) h3
  by_cases h4 : i<832
  · exact partCheck_at _ _ _ pointCheck_chunk_768 i (by omega) h4
  by_cases h5 : i<896
  · exact partCheck_at _ _ _ pointCheck_chunk_832 i (by omega) h5
  by_cases h6 : i<960
  · exact partCheck_at _ _ _ pointCheck_chunk_896 i (by omega) h6
  exact partCheck_at _ _ _ pointCheck_chunk_960 i (by omega) hhi

#print axioms pointCheck_from_512
end ConvexUnfolding.SectionK.ExteriorAtlas
