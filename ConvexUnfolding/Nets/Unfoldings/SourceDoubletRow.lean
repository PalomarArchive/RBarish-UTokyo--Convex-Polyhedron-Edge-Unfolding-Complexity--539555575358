module
public import ConvexUnfolding.Nets.Unfoldings.SourceSpokeRows
public import ConvexUnfolding.Nets.TheoremT.SourceSpokeReserve

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The moving endpoint of the lower spoke of a chain doublet

A cut spoke together with a cut incoming rung forces precisely the two
column vertices in its component. At the lower endpoint only the upper
curvature contributes. The product of its curvature, the lower ordinate,
and the spacing exceeds the schedule's row reserve.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourceSpokes
open Lean.Grind Std
open ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.SectionG.SourcePatchDual ConvexUnfolding.SectionG.DoubletClassification
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.Hol
open ConvexUnfolding.SectionC.SourcePlacement ConvexUnfolding.SectionC.SourceCurvatureMargin

theorem doublet_row (J L N T : Nat) (hn : 0<N) (ht : 0<T)
    (mask ss bs : List Bool) (hlen : bs.length=ss.length) (hN : N=3*ss.length)
    (hmask : BE.SW N mask=srcWord ss bs) (i r : Nat) (hi : i<N) (hr : r<2)
    (cut : bit (BE.SW N mask) (3*i+1+r)=false) (rung : bit (BE.SW N mask) (3*i)=false)
    (P : Nat → Point Rat) (u : Nat → Nat → Point Rat) (rest : Nat → Nat → Nat)
    (hroot : P r=rootPoint r) (hs : ∀ j, j<N → P (285+j)=(1/2,literalSourceY N T L j))
    (hκ : ∀ j, j<N → halfMass T<kap P u (DS.lfP N rest) (285+j) (DS.nbS N (285+j)))
    (hcomp : ∀ j, j<N → ∀ w∈DS.nbS N (285+j), EdgeCompat P u (DS.lfP N rest) (285+j) w)
    (hglue : ∀ j, j<N → ∀ w∈DS.nbS N (285+j), ¬MC.Kmask N mask (285+j) w →
      u (DS.lfP N rest (285+j) w) (285+j)=u (DS.lfP N rest w (285+j)) (285+j) ∧
      u (DS.lfP N rest (285+j) w) w=u (DS.lfP N rest w (285+j)) w) :
    FwdN.muStar J L N T ≤ det (sub (P (285+i)) (P r))
      (sub (u (DS.lfP N rest r (285+i)) (285+i)) (u (DS.lfP N rest (285+i) r) (285+i))) := by
  obtain ⟨l,hshape,hbound⟩ := spoke_boundary_info N mask ss bs hlen hN hmask i r hi hr cut
  rcases hshape with ⟨_,contra⟩|⟨hip,rfl⟩
  · rw [rung] at contra; cases contra
  · let lf := DS.lfP N rest
    let K := fun j => kap P u lf (285+j) (DS.nbS N (285+j))
    let q := sub (P (285+i)) (P r)
    have hrow := FwdR.lemma611_row_x P u lf (DS.nbS N) [285+(i-1),285+i] (285+i) r
      (packet_holonomy N i r hi hr P u rest _ (Or.inr ⟨hip,rfl⟩) (fun z hz w hnb hout he => by
        have hk := hbound z hz w hnb hout he
        rcases List.mem_cons.mp hz with h|h
        · subst z; exact hglue (i-1) (by omega) w hnb hk
        · obtain rfl := List.mem_singleton.mp h
          exact hglue i hi w hnb hk) hcomp) q
    change FwdN.muStar J L N T≤det q (sub (u (lf r (285+i)) (285+i)) (u (lf (285+i) r) (285+i)))
    rw [hrow]
    have hk := doublet_paid J L N T (i-1) hn ht (by omega) (K (i-1)) (hκ (i-1) (by omega))
    rw [show i-1+1=i by omega] at hk
    apply Rat.le_trans hk
    change K (i-1)*literalSourceY N T L i*(literalSourceY N T L (i-1)-literalSourceY N T L i)≤
      -(K (i-1)*dot q (sub (P (285+i)) (P (285+(i-1)))) +
        (K i*dot q (sub (P (285+i)) (P (285+i))) + 0))
    simp only [q,hroot,hs i hi,hs (i-1) (by omega),rootPoint]
    split <;> simp only [dot,sub] <;> grind

#print axioms doublet_row
end ConvexUnfolding.SectionK.SourceSpokes
