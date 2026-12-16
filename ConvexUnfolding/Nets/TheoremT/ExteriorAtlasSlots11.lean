module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasChecks

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Slots 5632 through 6143
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_5632 : partCheck slotCheck 5632 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_5696 : partCheck slotCheck 5696 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_5760 : partCheck slotCheck 5760 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_5824 : partCheck slotCheck 5824 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_5888 : partCheck slotCheck 5888 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_5952 : partCheck slotCheck 5952 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_6016 : partCheck slotCheck 6016 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_6080 : partCheck slotCheck 6080 64=true := by decide +kernel

theorem slotCheck_from_5632 (i : Nat) (hlo : 5632≤i) (hhi : i<6144) : slotCheck i=true := by
  by_cases h0 : i<5696
  · exact partCheck_at _ _ _ slotCheck_chunk_5632 i (by omega) h0
  by_cases h1 : i<5760
  · exact partCheck_at _ _ _ slotCheck_chunk_5696 i (by omega) h1
  by_cases h2 : i<5824
  · exact partCheck_at _ _ _ slotCheck_chunk_5760 i (by omega) h2
  by_cases h3 : i<5888
  · exact partCheck_at _ _ _ slotCheck_chunk_5824 i (by omega) h3
  by_cases h4 : i<5952
  · exact partCheck_at _ _ _ slotCheck_chunk_5888 i (by omega) h4
  by_cases h5 : i<6016
  · exact partCheck_at _ _ _ slotCheck_chunk_5952 i (by omega) h5
  by_cases h6 : i<6080
  · exact partCheck_at _ _ _ slotCheck_chunk_6016 i (by omega) h6
  exact partCheck_at _ _ _ slotCheck_chunk_6080 i (by omega) hhi

#print axioms slotCheck_from_5632
end ConvexUnfolding.SectionK.ExteriorAtlas
