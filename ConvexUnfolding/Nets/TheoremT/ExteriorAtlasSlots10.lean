module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasChecks

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Slots 5120 through 5631
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_5120 : partCheck slotCheck 5120 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_5184 : partCheck slotCheck 5184 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_5248 : partCheck slotCheck 5248 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_5312 : partCheck slotCheck 5312 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_5376 : partCheck slotCheck 5376 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_5440 : partCheck slotCheck 5440 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_5504 : partCheck slotCheck 5504 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_5568 : partCheck slotCheck 5568 64=true := by decide +kernel

theorem slotCheck_from_5120 (i : Nat) (hlo : 5120≤i) (hhi : i<5632) : slotCheck i=true := by
  by_cases h0 : i<5184
  · exact partCheck_at _ _ _ slotCheck_chunk_5120 i (by omega) h0
  by_cases h1 : i<5248
  · exact partCheck_at _ _ _ slotCheck_chunk_5184 i (by omega) h1
  by_cases h2 : i<5312
  · exact partCheck_at _ _ _ slotCheck_chunk_5248 i (by omega) h2
  by_cases h3 : i<5376
  · exact partCheck_at _ _ _ slotCheck_chunk_5312 i (by omega) h3
  by_cases h4 : i<5440
  · exact partCheck_at _ _ _ slotCheck_chunk_5376 i (by omega) h4
  by_cases h5 : i<5504
  · exact partCheck_at _ _ _ slotCheck_chunk_5440 i (by omega) h5
  by_cases h6 : i<5568
  · exact partCheck_at _ _ _ slotCheck_chunk_5504 i (by omega) h6
  exact partCheck_at _ _ _ slotCheck_chunk_5568 i (by omega) hhi

#print axioms slotCheck_from_5120
end ConvexUnfolding.SectionK.ExteriorAtlas
