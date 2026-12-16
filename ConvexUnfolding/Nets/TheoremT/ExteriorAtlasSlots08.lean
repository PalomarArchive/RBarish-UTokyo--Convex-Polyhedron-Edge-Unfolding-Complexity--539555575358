module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasChecks

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Slots 4096 through 4607
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_4096 : partCheck slotCheck 4096 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_4160 : partCheck slotCheck 4160 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_4224 : partCheck slotCheck 4224 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_4288 : partCheck slotCheck 4288 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_4352 : partCheck slotCheck 4352 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_4416 : partCheck slotCheck 4416 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_4480 : partCheck slotCheck 4480 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_4544 : partCheck slotCheck 4544 64=true := by decide +kernel

theorem slotCheck_from_4096 (i : Nat) (hlo : 4096≤i) (hhi : i<4608) : slotCheck i=true := by
  by_cases h0 : i<4160
  · exact partCheck_at _ _ _ slotCheck_chunk_4096 i (by omega) h0
  by_cases h1 : i<4224
  · exact partCheck_at _ _ _ slotCheck_chunk_4160 i (by omega) h1
  by_cases h2 : i<4288
  · exact partCheck_at _ _ _ slotCheck_chunk_4224 i (by omega) h2
  by_cases h3 : i<4352
  · exact partCheck_at _ _ _ slotCheck_chunk_4288 i (by omega) h3
  by_cases h4 : i<4416
  · exact partCheck_at _ _ _ slotCheck_chunk_4352 i (by omega) h4
  by_cases h5 : i<4480
  · exact partCheck_at _ _ _ slotCheck_chunk_4416 i (by omega) h5
  by_cases h6 : i<4544
  · exact partCheck_at _ _ _ slotCheck_chunk_4480 i (by omega) h6
  exact partCheck_at _ _ _ slotCheck_chunk_4544 i (by omega) hhi

#print axioms slotCheck_from_4096
end ConvexUnfolding.SectionK.ExteriorAtlas
