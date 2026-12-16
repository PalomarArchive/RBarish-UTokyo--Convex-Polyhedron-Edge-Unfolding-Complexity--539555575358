module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasChecks

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Points 0 through 511
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_0 : partCheck pointCheck 0 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_64 : partCheck pointCheck 64 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_128 : partCheck pointCheck 128 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_192 : partCheck pointCheck 192 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_256 : partCheck pointCheck 256 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_320 : partCheck pointCheck 320 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_384 : partCheck pointCheck 384 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_448 : partCheck pointCheck 448 64=true := by decide +kernel

theorem pointCheck_from_0 (i : Nat) (hlo : 0≤i) (hhi : i<512) : pointCheck i=true := by
  by_cases h0 : i<64
  · exact partCheck_at _ _ _ pointCheck_chunk_0 i (by omega) h0
  by_cases h1 : i<128
  · exact partCheck_at _ _ _ pointCheck_chunk_64 i (by omega) h1
  by_cases h2 : i<192
  · exact partCheck_at _ _ _ pointCheck_chunk_128 i (by omega) h2
  by_cases h3 : i<256
  · exact partCheck_at _ _ _ pointCheck_chunk_192 i (by omega) h3
  by_cases h4 : i<320
  · exact partCheck_at _ _ _ pointCheck_chunk_256 i (by omega) h4
  by_cases h5 : i<384
  · exact partCheck_at _ _ _ pointCheck_chunk_320 i (by omega) h5
  by_cases h6 : i<448
  · exact partCheck_at _ _ _ pointCheck_chunk_384 i (by omega) h6
  exact partCheck_at _ _ _ pointCheck_chunk_448 i (by omega) hhi

#print axioms pointCheck_from_0
end ConvexUnfolding.SectionK.ExteriorAtlas
