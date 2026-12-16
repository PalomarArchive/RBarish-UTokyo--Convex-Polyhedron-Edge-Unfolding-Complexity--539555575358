module

public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasFast

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Open rank intervals on exterior placement 5, edges 2540 through 2696
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_2540 : partCheck (edgeCheck 5) 2540 98=true :=
  grouped_part 5 2540 98 (by rw [← groupedEdgeN_eq]; decide +kernel)

set_option maxRecDepth 16000 in
theorem edgeCheck_chunk_5_2638 : partCheck (edgeCheck 5) 2638 59=true :=
  grouped_part 5 2638 59 (by rw [← groupedEdgeN_eq]; decide +kernel)

theorem edgeCheck_block_5_6 (z : Nat) (hlo : 2540≤z) (hhi : z<2697) : edgeCheck 5 z=true := by
  by_cases h0 : z<2638
  · exact partCheck_at _ _ _ edgeCheck_chunk_5_2540 z (by omega) h0
  exact partCheck_at _ _ _ edgeCheck_chunk_5_2638 z (by omega) hhi

#print axioms edgeCheck_block_5_6
end ConvexUnfolding.SectionK.ExteriorAtlas
