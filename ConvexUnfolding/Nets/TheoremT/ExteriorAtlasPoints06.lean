module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasChecks

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Points 3072 through 3583
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_3072 : partCheck pointCheck 3072 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_3136 : partCheck pointCheck 3136 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_3200 : partCheck pointCheck 3200 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_3264 : partCheck pointCheck 3264 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_3328 : partCheck pointCheck 3328 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_3392 : partCheck pointCheck 3392 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_3456 : partCheck pointCheck 3456 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_3520 : partCheck pointCheck 3520 64=true := by decide +kernel

theorem pointCheck_from_3072 (i : Nat) (hlo : 3072≤i) (hhi : i<3584) : pointCheck i=true := by
  by_cases h0 : i<3136
  · exact partCheck_at _ _ _ pointCheck_chunk_3072 i (by omega) h0
  by_cases h1 : i<3200
  · exact partCheck_at _ _ _ pointCheck_chunk_3136 i (by omega) h1
  by_cases h2 : i<3264
  · exact partCheck_at _ _ _ pointCheck_chunk_3200 i (by omega) h2
  by_cases h3 : i<3328
  · exact partCheck_at _ _ _ pointCheck_chunk_3264 i (by omega) h3
  by_cases h4 : i<3392
  · exact partCheck_at _ _ _ pointCheck_chunk_3328 i (by omega) h4
  by_cases h5 : i<3456
  · exact partCheck_at _ _ _ pointCheck_chunk_3392 i (by omega) h5
  by_cases h6 : i<3520
  · exact partCheck_at _ _ _ pointCheck_chunk_3456 i (by omega) h6
  exact partCheck_at _ _ _ pointCheck_chunk_3520 i (by omega) hhi

#print axioms pointCheck_from_3072
end ConvexUnfolding.SectionK.ExteriorAtlas
