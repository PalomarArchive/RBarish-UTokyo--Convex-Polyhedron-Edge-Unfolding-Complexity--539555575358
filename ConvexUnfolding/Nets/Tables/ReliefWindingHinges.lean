module
public import ConvexUnfolding.Nets.Tables.ReliefWindingSheet0
public import ConvexUnfolding.Nets.Tables.ReliefWindingSheet1
public import ConvexUnfolding.Nets.Tables.ReliefWindingSheet2
public import ConvexUnfolding.Nets.Tables.ReliefWindingSheet3
public import ConvexUnfolding.Nets.Tables.ReliefWindingSheet4
public import ConvexUnfolding.Nets.Tables.ReliefWindingSheet5
public import ConvexUnfolding.Nets.Tables.ReliefWindingSheet6
/-! Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Verification of fixed oriented sheet hinges
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets.Winding

open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

theorem edge_check (x j : Nat) (hx : x<2697) (hj : j<7) : placedEdge x j=true := by
  rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 by omega) with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact edges0 x hx
  · exact edges1 x hx
  · exact edges2 x hx
  · exact edges3 x hx
  · exact edges4 x hx
  · exact edges5 x hx
  · exact edges6 x hx

theorem placed_change (x j l w b : Nat) (hx : x<2697) (hport : isPortB (E0 x)=false)
    (hu : j=6 ↔ (I0 x).1<561) (hv : l=6 ↔ (I0 x).2<561)
    (hc : (j=6 ∧ l=6) ∨ (j<6 ∧ j=l) ∨ (j=6 ∧ l<6 ∧ E0 x=rimEdge l))
    (hw : w=(E0 x).1 ∨ w=(E0 x).2) (hb : b<4) :
    change (slope j (I0 x).1 b) (slope l (I0 x).2 b) (placedPoint j w) =
      addTriple (subTriple (potential l (I0 x).2 b) (potential j (I0 x).1 b))
        (correction (1797*j+(I0 x).1) (1797*l+(I0 x).2) b) := by
  have hlocal : localCheck j (I0 x).1 l (I0 x).2 (E0 x).1 (E0 x).2=true := by
    rcases hc with ⟨rfl,rfl⟩|⟨hj,rfl⟩|⟨rfl,hl,he⟩
    · have hh := edge_check x 6 hx (by decide)
      simpa only [placedEdge,hport,Bool.false_eq_true,if_false,hu.mp rfl,hv.mp rfl,and_self,if_true] using hh
    · have ha : 561≤(I0 x).1 := by omega
      have hc : 561≤(I0 x).2 := by omega
      have hh := edge_check x j hx (by omega)
      simp only [placedEdge,hport,Bool.false_eq_true,if_false,show ¬(I0 x).1<561 by omega,
        false_and,ha,hc,and_self,hj,if_true] at hh
      exact hh
    · have ha := hu.mp rfl
      have hc : ¬(I0 x).2<561 := by omega
      have hh := edge_check x l hx (by omega)
      have np : isPortB (E0 x)≠true := by rw [hport]; decide
      have notUpper : ¬((I0 x).1<561 ∧ (I0 x).2<561) := fun h => hc h.2
      have notLower : ¬(561≤(I0 x).1 ∧ 561≤(I0 x).2) := by omega
      rw [placedEdge,if_neg np,if_neg notUpper,if_neg notLower,if_pos (And.intro he hl)] at hh
      exact hh
  have h := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hlocal).2 b (List.mem_range.mpr hb))
  rcases hw with rfl|rfl
  · exact h.1
  · exact h.2

#print axioms placed_change
end ConvexUnfolding.SectionK.ReliefPackets.Winding
