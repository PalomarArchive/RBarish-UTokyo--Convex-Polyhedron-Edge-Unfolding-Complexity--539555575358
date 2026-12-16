module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 2, edges 2501 through 2696
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_2501 : partCheck (edgeCheck 2) 2501 192=true :=
  grouped_part 2 2501 192 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_2_2693 : partCheck (edgeCheck 2) 2693 4=true :=
  grouped_part 2 2693 4 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_2_6 (z : Nat) (hlo : 2501≤z) (hhi : z<2697) : edgeCheck 2 z=true := by
  by_cases h0 : z<2693
  · exact partCheck_at _ _ _ edgeCheck_chunk_2_2501 z (by omega) h0
  exact partCheck_at _ _ _ edgeCheck_chunk_2_2693 z (by omega) hhi

#print axioms edgeCheck_block_2_6
end ConvexUnfolding.SectionK.ExteriorAtlas
