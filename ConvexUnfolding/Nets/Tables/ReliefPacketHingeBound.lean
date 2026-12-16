module
public import ConvexUnfolding.Nets.Tables.ReliefPacketGrid
public import ConvexUnfolding.Nets.Heights.Transition
public import ConvexUnfolding.Nets.Canonical.PerturbAlgebra

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Additive changes of the nominal coefficients across one hinge

The equality of the two endpoint velocities gives a fixed change of
rotation and a fixed change of translation. Neither change depends on
the size of the coefficients accumulated before this hinge.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.ReliefPackets
open ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.HGT

def rigidAt (g : Q2) (k : Rat × Q2) (p : Q2) :=
  add2 (strain g p) (killing k.1 k.2 p)

theorem coefficient_step (u v : Q2) (k l : Rat × Q2) (a b : Q2)
    (hc : dot2 (sub2 u v) (sub2 b a)=0) (hne : dot2 (sub2 b a) (sub2 b a)≠0)
    (ha : rigidAt v l a=rigidAt u k a) (hb : rigidAt v l b=rigidAt u k b) :
    l.1=k.1-det2 u v/2 ∧
    l.2=add2 k.2 (add2 (sub2 (strain u a) (strain v a)) (scale2 (det2 u v/2) (J2 a))) := by
  have hs := transition_rotation u v a b hc
  have x0 := congrArg Prod.fst ha
  have x1 := congrArg Prod.fst hb
  have y0 := congrArg Prod.snd ha
  have y1 := congrArg Prod.snd hb
  have sx := congrArg Prod.fst hs
  have sy := congrArg Prod.snd hs
  simp only [rigidAt,killing,add2,sub2,scale2,J2] at x0 x1 y0 y1 sx sy
  have homega : l.1=k.1-det2 u v/2 := by
    by_cases h : l.1=k.1-det2 u v/2
    · exact h
    · have hx : b.1=a.1 := by grind
      have hy : b.2=a.2 := by grind
      exact False.elim (hne (by simp only [dot2,sub2,hx,hy,Rat.sub_self,Rat.zero_mul,Rat.add_zero]))
  refine ⟨homega,?_⟩
  apply Prod.ext <;> simp only [add2,sub2,scale2,J2] <;> grind

theorem coefficient_step_bound (D E M R : Rat) (u v a : Q2) (k l : Rat × Q2)
    (hu : VectorBox D M u) (hv : VectorBox D M v) (ha : VectorBox E R a)
    (h : l.1=k.1-det2 u v/2 ∧
      l.2=add2 k.2 (add2 (sub2 (strain u a) (strain v a)) (scale2 (det2 u v/2) (J2 a))))
    (n : Nat) (ho : ScalarBox (2*D*D) ((n:Rat)*(M*M)) k.1)
    (ht : VectorBox ((2*D*D)*E) ((n:Rat)*(3*M*M*R)) k.2) :
    ScalarBox (2*D*D) (((n+1:Nat):Rat)*(M*M)) l.1 ∧
      VectorBox ((2*D*D)*E) (((n+1:Nat):Rat)*(3*M*M*R)) l.2 := by
  have hr : ScalarBox (2*D*D) (M*M) (det2 u v/2) := by
    have hh := (vector_det hu hv).half
    simpa only [det2,show 2*(D*D)=2*D*D by grind,show 2*M*M/2=M*M by grind] using hh
  have hs : VectorBox ((2*D*D)*E) (M*M*R+M*M*R) (sub2 (strain u a) (strain v a)) :=
    vector_sub (vector_strain hu ha) (vector_strain hv ha)
  have hz := vector_scale hr (vector_J ha)
  have hq := vector_add ht (vector_add hs hz)
  rw [h.1,h.2]
  constructor
  · have hmag : ((n+1:Nat):Rat)*(M*M)=(n:Rat)*(M*M)+M*M := by simp only [Rat.natCast_add,Rat.natCast_ofNat]; grind
    rw [hmag]
    exact ho.sub hr
  · have hmag : ((n+1:Nat):Rat)*(3*M*M*R)=(n:Rat)*(3*M*M*R)+((M*M*R+M*M*R)+(M*M)*R) := by
      simp only [Rat.natCast_add,Rat.natCast_ofNat]; grind
    rw [hmag]
    exact hq

#print axioms coefficient_step
#print axioms coefficient_step_bound
end ConvexUnfolding.SectionK.ReliefPackets
