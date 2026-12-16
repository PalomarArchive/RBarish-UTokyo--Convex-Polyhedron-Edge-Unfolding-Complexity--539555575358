module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasChecks

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Points 2560 through 3071
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_2560 : partCheck pointCheck 2560 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_2624 : partCheck pointCheck 2624 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_2688 : partCheck pointCheck 2688 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_2752 : partCheck pointCheck 2752 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_2816 : partCheck pointCheck 2816 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_2880 : partCheck pointCheck 2880 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_2944 : partCheck pointCheck 2944 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_3008 : partCheck pointCheck 3008 64=true := by decide +kernel

theorem pointCheck_from_2560 (i : Nat) (hlo : 2560≤i) (hhi : i<3072) : pointCheck i=true := by
  by_cases h0 : i<2624
  · exact partCheck_at _ _ _ pointCheck_chunk_2560 i (by omega) h0
  by_cases h1 : i<2688
  · exact partCheck_at _ _ _ pointCheck_chunk_2624 i (by omega) h1
  by_cases h2 : i<2752
  · exact partCheck_at _ _ _ pointCheck_chunk_2688 i (by omega) h2
  by_cases h3 : i<2816
  · exact partCheck_at _ _ _ pointCheck_chunk_2752 i (by omega) h3
  by_cases h4 : i<2880
  · exact partCheck_at _ _ _ pointCheck_chunk_2816 i (by omega) h4
  by_cases h5 : i<2944
  · exact partCheck_at _ _ _ pointCheck_chunk_2880 i (by omega) h5
  by_cases h6 : i<3008
  · exact partCheck_at _ _ _ pointCheck_chunk_2944 i (by omega) h6
  exact partCheck_at _ _ _ pointCheck_chunk_3008 i (by omega) hhi

#print axioms pointCheck_from_2560
end ConvexUnfolding.SectionK.ExteriorAtlas
