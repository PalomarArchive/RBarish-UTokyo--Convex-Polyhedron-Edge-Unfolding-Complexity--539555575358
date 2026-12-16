module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasChecks

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Points 3584 through 4003
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_3584 : partCheck pointCheck 3584 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_3648 : partCheck pointCheck 3648 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_3712 : partCheck pointCheck 3712 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_3776 : partCheck pointCheck 3776 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_3840 : partCheck pointCheck 3840 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_3904 : partCheck pointCheck 3904 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_3968 : partCheck pointCheck 3968 36=true := by decide +kernel

theorem pointCheck_from_3584 (i : Nat) (hlo : 3584≤i) (hhi : i<4004) : pointCheck i=true := by
  by_cases h0 : i<3648
  · exact partCheck_at _ _ _ pointCheck_chunk_3584 i (by omega) h0
  by_cases h1 : i<3712
  · exact partCheck_at _ _ _ pointCheck_chunk_3648 i (by omega) h1
  by_cases h2 : i<3776
  · exact partCheck_at _ _ _ pointCheck_chunk_3712 i (by omega) h2
  by_cases h3 : i<3840
  · exact partCheck_at _ _ _ pointCheck_chunk_3776 i (by omega) h3
  by_cases h4 : i<3904
  · exact partCheck_at _ _ _ pointCheck_chunk_3840 i (by omega) h4
  by_cases h5 : i<3968
  · exact partCheck_at _ _ _ pointCheck_chunk_3904 i (by omega) h5
  exact partCheck_at _ _ _ pointCheck_chunk_3968 i (by omega) hhi

#print axioms pointCheck_from_3584
end ConvexUnfolding.SectionK.ExteriorAtlas
