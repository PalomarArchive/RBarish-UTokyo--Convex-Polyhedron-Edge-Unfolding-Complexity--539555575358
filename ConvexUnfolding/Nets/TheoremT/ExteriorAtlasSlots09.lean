module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasChecks

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Slots 4608 through 5119
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_4608 : partCheck slotCheck 4608 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_4672 : partCheck slotCheck 4672 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_4736 : partCheck slotCheck 4736 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_4800 : partCheck slotCheck 4800 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_4864 : partCheck slotCheck 4864 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_4928 : partCheck slotCheck 4928 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_4992 : partCheck slotCheck 4992 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_5056 : partCheck slotCheck 5056 64=true := by decide +kernel

theorem slotCheck_from_4608 (i : Nat) (hlo : 4608≤i) (hhi : i<5120) : slotCheck i=true := by
  by_cases h0 : i<4672
  · exact partCheck_at _ _ _ slotCheck_chunk_4608 i (by omega) h0
  by_cases h1 : i<4736
  · exact partCheck_at _ _ _ slotCheck_chunk_4672 i (by omega) h1
  by_cases h2 : i<4800
  · exact partCheck_at _ _ _ slotCheck_chunk_4736 i (by omega) h2
  by_cases h3 : i<4864
  · exact partCheck_at _ _ _ slotCheck_chunk_4800 i (by omega) h3
  by_cases h4 : i<4928
  · exact partCheck_at _ _ _ slotCheck_chunk_4864 i (by omega) h4
  by_cases h5 : i<4992
  · exact partCheck_at _ _ _ slotCheck_chunk_4928 i (by omega) h5
  by_cases h6 : i<5056
  · exact partCheck_at _ _ _ slotCheck_chunk_4992 i (by omega) h6
  exact partCheck_at _ _ _ slotCheck_chunk_5056 i (by omega) hhi

#print axioms slotCheck_from_4608
end ConvexUnfolding.SectionK.ExteriorAtlas
