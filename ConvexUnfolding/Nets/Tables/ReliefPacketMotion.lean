module
public import ConvexUnfolding.Nets.TheoremT.FirstOrder
public import ConvexUnfolding.Development.CanonicalTreeUnfolding

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Extending zero infinitesimal strain from two triangle corners
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.RationalTreeDevelopment
open ConvexUnfolding.PlaneRigidity ConvexUnfolding.CanonicalTreeUnfolding
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.PropW ConvexUnfolding.RationalDevelopmentCertificate

theorem rigid_zero_at_edge (t : Triangle Rat) (hn : Nondegenerate t) (V : Fin 3 → Point Rat)
    (hs : ∀ a b, dot (sub (corner t b) (corner t a)) (sub (V b) (V a))=0)
    (a b : Fin 3) (hab : a≠b) (ha : V a=(0,0)) (hb : V b=(0,0)) (k : Fin 3) : V k=(0,0) := by
  let om := omegaOf t.a t.b (V 0) (V 1)
  let c := sub (V 0) (smul om (J t.a))
  have hv (i : Fin 3) : V i=add (smul om (J (corner t i))) c := killing_corner t V hn hs i
  have e0 := (hv a).symm.trans ha
  have e1 := (hv b).symm.trans hb
  have he := hinge_length_nonzero _ _ _ (hingeView_nondegenerate t a b hab hn)
  change sq (sub (corner t b) (corner t a))≠0 at he
  have ea := congrArg Prod.fst e0
  have eb := congrArg Prod.fst e1
  have fa := congrArg Prod.snd e0
  have fb := congrArg Prod.snd e1
  simp only [add,smul,J] at ea eb fa fb
  have hz : om=0 := by
    by_cases z : om=0
    · exact z
    · have hx : (corner t b).1=(corner t a).1 := by grind
      have hy : (corner t b).2=(corner t a).2 := by grind
      exact False.elim (he (by simp only [sq,sub,dot,hx,hy,Rat.sub_self,Rat.zero_mul,Rat.add_zero]))
  rw [hv k]
  apply Prod.ext <;> simp only [add,smul,J] <;> grind

#print axioms rigid_zero_at_edge
end ConvexUnfolding.SectionK.ReliefPackets
