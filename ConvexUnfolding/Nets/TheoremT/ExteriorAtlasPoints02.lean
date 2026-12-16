module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasChecks

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Points 1024 through 1535
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_1024 : partCheck pointCheck 1024 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_1088 : partCheck pointCheck 1088 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_1152 : partCheck pointCheck 1152 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_1216 : partCheck pointCheck 1216 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_1280 : partCheck pointCheck 1280 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_1344 : partCheck pointCheck 1344 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_1408 : partCheck pointCheck 1408 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_1472 : partCheck pointCheck 1472 64=true := by decide +kernel

theorem pointCheck_from_1024 (i : Nat) (hlo : 1024≤i) (hhi : i<1536) : pointCheck i=true := by
  by_cases h0 : i<1088
  · exact partCheck_at _ _ _ pointCheck_chunk_1024 i (by omega) h0
  by_cases h1 : i<1152
  · exact partCheck_at _ _ _ pointCheck_chunk_1088 i (by omega) h1
  by_cases h2 : i<1216
  · exact partCheck_at _ _ _ pointCheck_chunk_1152 i (by omega) h2
  by_cases h3 : i<1280
  · exact partCheck_at _ _ _ pointCheck_chunk_1216 i (by omega) h3
  by_cases h4 : i<1344
  · exact partCheck_at _ _ _ pointCheck_chunk_1280 i (by omega) h4
  by_cases h5 : i<1408
  · exact partCheck_at _ _ _ pointCheck_chunk_1344 i (by omega) h5
  by_cases h6 : i<1472
  · exact partCheck_at _ _ _ pointCheck_chunk_1408 i (by omega) h6
  exact partCheck_at _ _ _ pointCheck_chunk_1472 i (by omega) hhi

#print axioms pointCheck_from_1024
end ConvexUnfolding.SectionK.ExteriorAtlas
