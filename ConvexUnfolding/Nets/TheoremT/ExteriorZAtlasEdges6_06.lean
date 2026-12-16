module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 6, edges 2357 through 2696
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_2357 : partCheck (edgeCheck 6) 2357 192=true :=
  grouped_part 6 2357 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_6_2549 : partCheck (edgeCheck 6) 2549 148=true :=
  grouped_part 6 2549 148 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_6_6 (z : Nat) (hlo : 2357≤z) (hhi : z<2697) : edgeCheck 6 z=true := by
  by_cases h0 : z<2549
  · exact partCheck_at _ _ _ edgeCheck_chunk_6_2357 z (by omega) h0
  exact partCheck_at _ _ _ edgeCheck_chunk_6_2549 z (by omega) hhi

#print axioms edgeCheck_block_6_6
end ConvexUnfolding.SectionK.ExteriorAtlas
