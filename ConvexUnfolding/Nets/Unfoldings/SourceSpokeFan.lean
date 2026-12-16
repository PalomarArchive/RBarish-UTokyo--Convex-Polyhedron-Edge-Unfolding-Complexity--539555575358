module
public import ConvexUnfolding.Nets.Unfoldings.SourceSpokeRows
public import ConvexUnfolding.Nets.Unfoldings.SourceOrders
public import ConvexUnfolding.Nets.Obstruction.MarkedFan
public import ConvexUnfolding.Nets.PropW.Program
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryHinges

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Retained source spokes give an actual marked fan of checker records

Every crossed hinge carries the same spatial root. The fan extends to the
bottom face at level N on either side of the column.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourceSpokes
open Lean.Grind Std
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.BinaryTarget ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionJ
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionG.ReachTools ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh

theorem side_root_corner (N r i : Nat) (hn : 0<N) (hr : r<2) (hi : i≤N) :
    ∃ k : Fin 3, SourceFlat.label N (sideFace N r i) k=r := by
  have hh : r=0 ∨ r=1 := by omega
  unfold sideFace
  split
  next h =>
    rcases hh with rfl|rfl
    · refine ⟨1,?_⟩
      rw [Nat.add_zero,SourceFlat.label,SourceFlat.gen_left N i h]; rfl
    · refine ⟨0,?_⟩
      rw [SourceFlat.label,SourceFlat.gen_right N i h]; rfl
  next h =>
    rcases hh with rfl|rfl
    · exact ⟨0,by rw [SourceFlat.label,SourceFlat.gen_base N hn]; rfl⟩
    · exact ⟨1,by rw [SourceFlat.label,SourceFlat.gen_base N hn]; rfl⟩

theorem spoke_ends (N r i : Nat) (hr : r<2) (hi : i<N) :
    patchEnds N i (1+r)=(sideFace N r i,sideFace N r (i+1)) := by
  rw [patchEnds_explicit N i (1+r) hi]
  have hh : r=0 ∨ r=1 := by omega
  by_cases h : i+1<N <;> rcases hh with rfl|rfl <;>
    simp [sideFace,hi,h] <;> omega

theorem retained_interval_fan (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (M : W) (hroute : RouteValid (Labels.mesh x) M (traversal (Labels.mesh x) M))
    (r a b : Nat) (hr : r<2) (hab : a≤b) (hb : b≤srcN x)
    (hkeep : ∀ i, a≤i → i<b → bit (BE.SW (srcN x) M) (3*i+1+r)=true) :
    let fi := Labels.faceInTree x M
    FwdB2.FanT (Labels.mesh x) M (fi (sideFace (srcN x) r a)) (fi (sideFace (srcN x) r b)) := by
  intro fi
  let N := srcN x
  let m := Labels.mesh x
  let J := fun i => fi (sideFace N r i)
  let v := pointAt (points (Labels.data x)) r
  let Carries := fun j => j<CT.trF m M ∧ FwdB.SCorner v (DeterministicTreeChecker.face (CT.trIn m M) j)
  let step := fun i j => FwdB2.JoinedT m M i j ∧ Carries i ∧ Carries j
  obtain ⟨ord,hord⟩ := source_record_orders x src hx M hroute
  have hc (i : Nat) (hi : i≤N) : Carries (J i) := by
    have hbound : sideFace N r i≤2*N := by unfold sideFace; split <;> omega
    have hj := full_face_tree_lt x src hx M hroute (sideFace N r i) (by unfold Ext.nFaces; omega)
    obtain ⟨k,hk⟩ := side_root_corner N r i (Val.srcN_pos x src hx) hr hi
    let p := (ord (sideFace N r i)).index k
    have hl : Labels.recordLabel x M (J i) p=r := (hord _ hbound k).trans hk
    have hp := Labels.record_corner x src hx M hroute (J i) hj p
    rw [hl] at hp
    refine ⟨hj,?_⟩
    rcases MaskPermutation.fin3_cases p with h|h|h
    · rw [h] at hp; exact Or.inl hp.symm
    · rw [h] at hp; exact Or.inr (Or.inl hp.symm)
    · rw [h] at hp; exact Or.inr (Or.inr hp.symm)
  have join (i : Nat) (hl : a≤i) (hu : i<b) : step (J i) (J (i+1)) := by
    have hi : i<N := by omega
    let p := srcPos N (3*i+(1+r))
    obtain ⟨hp,_,hends⟩ := source_record_edge x src hx M i (1+r) hi (by omega)
    have hbit := hkeep i hl hu
    rw [BE.SW,srcPart,bit_ofFn _ _ (by omega)] at hbit
    have hbp : M.getD p false=true := by simpa only [p,N,Nat.add_assoc,bit] using hbit
    have hj := FanGlue.joined_of_edge m M hroute p hp hbp
    rw [spoke_ends N r i hr hi] at hends
    refine ⟨?_,hc i (by omega),hc (i+1) (by omega)⟩
    rcases hends with ⟨e0,e1⟩|⟨e0,e1⟩
    · rw [e0,e1] at hj
      exact hj
    · rw [e0,e1] at hj
      exact Or.comm.mp hj
  have path (n : Nat) (hn : a+n≤b) : Reach step (J a) (J (a+n)) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact reach_trans (ih (by omega)) (reach_single (join (a+n) (by omega) (by omega)))
  have hp := path (b-a) (by omega)
  rw [show a+(b-a)=b by omega] at hp
  exact FanGlue.fan_from_walk m M v _ _ (hc a (by omega)) hp

#print axioms retained_interval_fan
end ConvexUnfolding.SectionK.SourceSpokes
