module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasChecks

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Slots 6144 through 6306
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_6144 : partCheck slotCheck 6144 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_6208 : partCheck slotCheck 6208 64=true := by decide +kernel

set_option maxRecDepth 10000 in
theorem slotCheck_chunk_6272 : partCheck slotCheck 6272 35=true := by decide +kernel

theorem slotCheck_from_6144 (i : Nat) (hlo : 6144≤i) (hhi : i<6307) : slotCheck i=true := by
  by_cases h0 : i<6208
  · exact partCheck_at _ _ _ slotCheck_chunk_6144 i (by omega) h0
  by_cases h1 : i<6272
  · exact partCheck_at _ _ _ slotCheck_chunk_6208 i (by omega) h1
  exact partCheck_at _ _ _ slotCheck_chunk_6272 i (by omega) hhi

#print axioms slotCheck_from_6144
end ConvexUnfolding.SectionK.ExteriorAtlas
