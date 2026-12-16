module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasChecks

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Points 1536 through 2047
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_1536 : partCheck pointCheck 1536 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_1600 : partCheck pointCheck 1600 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_1664 : partCheck pointCheck 1664 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_1728 : partCheck pointCheck 1728 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_1792 : partCheck pointCheck 1792 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_1856 : partCheck pointCheck 1856 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_1920 : partCheck pointCheck 1920 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem pointCheck_chunk_1984 : partCheck pointCheck 1984 64=true := by decide +kernel

theorem pointCheck_from_1536 (i : Nat) (hlo : 1536≤i) (hhi : i<2048) : pointCheck i=true := by
  by_cases h0 : i<1600
  · exact partCheck_at _ _ _ pointCheck_chunk_1536 i (by omega) h0
  by_cases h1 : i<1664
  · exact partCheck_at _ _ _ pointCheck_chunk_1600 i (by omega) h1
  by_cases h2 : i<1728
  · exact partCheck_at _ _ _ pointCheck_chunk_1664 i (by omega) h2
  by_cases h3 : i<1792
  · exact partCheck_at _ _ _ pointCheck_chunk_1728 i (by omega) h3
  by_cases h4 : i<1856
  · exact partCheck_at _ _ _ pointCheck_chunk_1792 i (by omega) h4
  by_cases h5 : i<1920
  · exact partCheck_at _ _ _ pointCheck_chunk_1856 i (by omega) h5
  by_cases h6 : i<1984
  · exact partCheck_at _ _ _ pointCheck_chunk_1920 i (by omega) h6
  exact partCheck_at _ _ _ pointCheck_chunk_1984 i (by omega) hhi

#print axioms pointCheck_from_1536
end ConvexUnfolding.SectionK.ExteriorAtlas
