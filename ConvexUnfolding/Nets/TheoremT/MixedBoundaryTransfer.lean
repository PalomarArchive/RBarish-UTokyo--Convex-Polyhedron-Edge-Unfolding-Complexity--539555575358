module
public import ConvexUnfolding.Nets.TheoremT.MixedHingeBarrier
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryPhysical
public import ConvexUnfolding.Nets.Strong.StrongRestrict

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Closed crossing transfer in the signed physical corner order
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionI.Strong

def ClosedApart (A B : Triangle Rat) := ∀ p, Closed A p → Closed B p → False

private theorem circle_area (a b c : Point Rat) :
    orient b c a=orient a b c ∧ orient c a b=orient a b c := by unfold orient; constructor <;> grind

private theorem reverse_area (a b c : Point Rat) : orient b a c= -orient a b c := by unfold orient; grind

private theorem local_cross (a b c w : Point Rat) (T G : Triangle Rat) (χ : Rat) (hχ : χ=1 ∨ χ= -1)
    (hT : Counterclockwise T) (hG : Counterclockwise G) (ha : Closed T a) (hb : Closed T b) (hw : Closed G w)
    (hc : 0<χ*orient a b c) (h0 : χ*orient a b w<0)
    (h1 : 0<χ*orient b c w) (h2 : 0<χ*orient c a w)
    (dis : ClosedApart T G) : ClosedApart (⟨a,b,c⟩ : Triangle Rat) G := by
  have dint : InteriorsDisjoint T G := fun p ⟨hl,hr⟩ => dis p (interior_closed _ _ hl) (interior_closed _ _ hr)
  have wca := (circle_area c a w).2
  have wcb : orient w c b= -orient b c w := by unfold orient; grind
  intro p hp hg
  rcases hχ with rfl|rfl
  · have check := closed_hinge_barrier a b c w T G hT hG dint ha hb hw (by grind) (by grind)
      (by grind) (by grind) p hp hg
    exact dis p check.1 hg
  · have flip : Closed (⟨b,a,c⟩ : Triangle Rat) p :=
      (Restrict.closed_permute .bac (⟨a,b,c⟩ : Triangle Rat) p).mpr hp
    have hca := reverse_area a b c
    have haw := reverse_area a b w
    have check := closed_hinge_barrier b a c w T G hT hG dint hb ha hw (by grind) (by grind)
      (by grind) (by grind) p flip hg
    exact dis p check.1 hg

private def cyclicOrder (i : Fin 3) : Order := if i.val=0 then .abc else if i.val=1 then .bca else .cab

private theorem cyclic_corners (A : Triangle Rat) (o : Order) (i : Fin 3) :
    permute (cyclicOrder i) (permute o A)=
      ⟨corner A (o.index i),corner A (o.index (ccNext i)),corner A (o.index (ccNext (ccNext i)))⟩ := by
  rcases fin3_cases i with rfl|rfl|rfl <;> cases o <;> rfl

theorem fixed_cross_transfer (A T G : Triangle Rat) (o : Order) (i : Fin 3) (w : Point Rat)
    (χ : Rat) (hχ : χ=1 ∨ χ= -1) (hT : Counterclockwise T) (hG : Counterclockwise G)
    (ha : Closed T (corner A (o.index i))) (hb : Closed T (corner A (o.index (ccNext i)))) (hw : Closed G w)
    (area : 0<χ*orient (corner A (o.index i)) (corner A (o.index (ccNext i))) (corner A (o.index (ccNext (ccNext i)))))
    (sides : ∀ n : Fin 3,
      let v := χ*orient (corner A (o.index n)) (corner A (o.index (ccNext n))) w
      if n.val=i.val then v<0 else 0<v) (dis : ClosedApart T G) : ClosedApart A G := by
  have nd : (ccNext i).val≠i.val ∧ (ccNext (ccNext i)).val≠i.val ∧ ccNext (ccNext (ccNext i))=i := by
    rcases fin3_cases i with rfl|rfl|rfl <;> decide +kernel
  have first := sides i
  have second := sides (ccNext i)
  have third := sides (ccNext (ccNext i))
  simp only [ite_true] at first
  simp only [nd.1,ite_false] at second
  simp only [nd.2.1,nd.2.2,ite_false] at third
  have hh := local_cross _ _ _ w T G χ hχ hT hG ha hb hw area first second third dis
  intro p hp hg
  apply hh p _ hg
  rw [←cyclic_corners A o i]
  exact (Restrict.closed_permute _ _ _).mpr ((Restrict.closed_permute _ _ _).mpr hp)

#print axioms fixed_cross_transfer
end ConvexUnfolding.SectionK.MixedFaces
