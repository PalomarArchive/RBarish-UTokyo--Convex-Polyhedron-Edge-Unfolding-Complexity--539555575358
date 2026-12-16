module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasChecks

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Points 2048 through 2559
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_2048 : partCheck pointCheck 2048 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_2112 : partCheck pointCheck 2112 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_2176 : partCheck pointCheck 2176 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_2240 : partCheck pointCheck 2240 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_2304 : partCheck pointCheck 2304 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_2368 : partCheck pointCheck 2368 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_2432 : partCheck pointCheck 2432 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_2496 : partCheck pointCheck 2496 64=true := by decide +kernel

theorem pointCheck_from_2048 (i : Nat) (hlo : 2048≤i) (hhi : i<2560) : pointCheck i=true := by
  by_cases h0 : i<2112
  · exact partCheck_at _ _ _ pointCheck_chunk_2048 i (by omega) h0
  by_cases h1 : i<2176
  · exact partCheck_at _ _ _ pointCheck_chunk_2112 i (by omega) h1
  by_cases h2 : i<2240
  · exact partCheck_at _ _ _ pointCheck_chunk_2176 i (by omega) h2
  by_cases h3 : i<2304
  · exact partCheck_at _ _ _ pointCheck_chunk_2240 i (by omega) h3
  by_cases h4 : i<2368
  · exact partCheck_at _ _ _ pointCheck_chunk_2304 i (by omega) h4
  by_cases h5 : i<2432
  · exact partCheck_at _ _ _ pointCheck_chunk_2368 i (by omega) h5
  by_cases h6 : i<2496
  · exact partCheck_at _ _ _ pointCheck_chunk_2432 i (by omega) h6
  exact partCheck_at _ _ _ pointCheck_chunk_2496 i (by omega) hhi

#print axioms pointCheck_from_2048
end ConvexUnfolding.SectionK.ExteriorAtlas
