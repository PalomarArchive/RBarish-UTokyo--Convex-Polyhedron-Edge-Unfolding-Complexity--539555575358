module
public import ConvexUnfolding.Nets.Unfoldings.SourceSpokeFan
public import ConvexUnfolding.Nets.Unfoldings.SourceVertexPattern

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Retained paths around a source vertex in the checker

At the terminal level the two lower sectors are the same triangle.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.SourceSpokes
open Lean.Grind Std
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SpatialDevelopmentCertificate
open ConvexUnfolding.BinaryTarget ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionG.ReachTools
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionJ.Development.SourceFlat

def sectorFace (N i d : Nat) : Nat :=
  if d=0 then sideFace N 0 i else if d=1 then sideFace N 1 i
  else if d=2 then sideFace N 1 (i+1) else sideFace N 0 (i+1)

theorem sector_label (N i d : Nat) (hi : i<N) :
    sectorFace N i d≤2*N ∧ ∃ k : Fin 3, label N (sectorFace N i d) k=285+i := by
  by_cases hj : i+1<N
  · have ha : ∃ k : Fin 3, label N (2*(i+1)+1) k=285+i :=
      ⟨1,by rw [label,gen_right N (i+1) hj]; change prevLabel (i+1)=_; rw [prev_next]⟩
    have hb : ∃ k : Fin 3, label N (2*(i+1)) k=285+i :=
      ⟨0,by rw [label,gen_left N (i+1) hj]; change prevLabel (i+1)=_; rw [prev_next]⟩
    have hc : ∃ k : Fin 3, label N (2*i) k=285+i := ⟨2,by rw [label,gen_left N i hi]; rfl⟩
    have hd : ∃ k : Fin 3, label N (2*i+1) k=285+i := ⟨2,by rw [label,gen_right N i hi]; rfl⟩
    unfold sectorFace
    repeat' split
    all_goals simp only [sideFace,hi,hj,ite_true,Nat.add_zero]
    all_goals exact ⟨by omega,by assumption⟩
  · have ha : ∃ k : Fin 3, label N (2*N) k=285+i :=
      ⟨2,by rw [label,gen_base N (by omega)]; change 284+N=_; omega⟩
    have hc : ∃ k : Fin 3, label N (2*i) k=285+i := ⟨2,by rw [label,gen_left N i hi]; rfl⟩
    have hd : ∃ k : Fin 3, label N (2*i+1) k=285+i := ⟨2,by rw [label,gen_right N i hi]; rfl⟩
    unfold sectorFace
    repeat' split
    all_goals simp only [sideFace,hi,hj,ite_true,ite_false,Nat.add_zero]
    all_goals exact ⟨by omega,by assumption⟩

theorem sector_edge (S : List Bool) (N i d : Nat) (hi : i<N) (hd : d<4) (hk : sectorBit S N i d=true) :
    sectorFace N i d=sectorFace N i ((d+1)%4) ∨ GAdj N S (sectorFace N i d) (sectorFace N i ((d+1)%4)) := by
  have cases4 : d=0 ∨ d=1 ∨ d=2 ∨ d=3 := by omega
  rcases cases4 with rfl|rfl|rfl|rfl
  · right
    exact ⟨i,0,hi,by decide,hk,by rw [patchEnds_explicit N i 0 hi]; left; simp [sectorFace,sideFace,hi]⟩
  · right
    refine ⟨i,2,hi,by decide,hk,?_⟩
    rw [spoke_ends N 1 i (by decide) hi]; left; exact ⟨rfl,rfl⟩
  · by_cases h : i+1<N
    · right
      refine ⟨i+1,0,h,by decide,?_,?_⟩
      · simpa [sectorBit,h] using hk
      · rw [patchEnds_explicit N (i+1) 0 h]; right; simp [sectorFace,sideFace,h]
    · left; simp [sectorFace,sideFace,h]
  · right
    refine ⟨i,1,hi,by decide,hk,?_⟩
    rw [spoke_ends N 0 i (by decide) hi]; right; exact ⟨rfl,rfl⟩

theorem source_adj_joined (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (M : W) (hr : RouteValid (Labels.mesh x) M (traversal (Labels.mesh x) M))
    (f g : Nat) (h : GAdj (srcN x) (BE.SW (srcN x) M) f g) :
    FwdB2.JoinedT (Labels.mesh x) M (Labels.faceInTree x M f) (Labels.faceInTree x M g) := by
  obtain ⟨i,k,hi,hk,hbit,hfg⟩ := h
  let p := srcPos (srcN x) (3*i+k)
  obtain ⟨hp,_,hends⟩ := source_record_edge x src hx M i k hi hk
  rw [BE.SW,srcPart,bit_ofFn _ _ (by omega)] at hbit
  have hj := FanGlue.joined_of_edge (Labels.mesh x) M hr p hp hbit
  have hj' : FwdB2.JoinedT (Labels.mesh x) M (Labels.faceInTree x M (patchEnds (srcN x) i k).1)
      (Labels.faceInTree x M (patchEnds (srcN x) i k).2) := by
    rcases hends with ⟨h0,h1⟩|⟨h0,h1⟩ <;> rw [h0,h1] at hj
    · exact hj
    · exact Or.comm.mp hj
  rcases hfg with ⟨h0,h1⟩|⟨h0,h1⟩ <;> rw [h0,h1] at hj'
  · exact hj'
  · exact Or.comm.mp hj'

private theorem flatten_walk {R : Nat → Nat → Prop} {i j : Nat} (h : Reach (Reach R) i j) : Reach R i j := by
  induction h with
  | refl => exact .refl
  | step _ h ih => exact reach_trans ih h

theorem sector_fan (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src)
    (M : W) (hr : RouteValid (Labels.mesh x) M (traversal (Labels.mesh x) M))
    (i : Nat) (hi : i<srcN x) (a b : Fin 4)
    (ha : forwardArc (sectorBit (BE.SW (srcN x) M) (srcN x) i) a.val b.val=true ∨
      forwardArc (sectorBit (BE.SW (srcN x) M) (srcN x) i) b.val a.val=true) :
    let J := fun d => Labels.faceInTree x M (sectorFace (srcN x) i d)
    FwdB2.FanT (Labels.mesh x) M (J a.val) (J b.val) := by
  intro J
  let m := Labels.mesh x
  let v := pointAt (points (Labels.data x)) (285+i)
  let C := fun n => n<CT.trF m M ∧ FwdB.SCorner v (DeterministicTreeChecker.face (CT.trIn m M) n)
  let R := fun n q => FwdB2.JoinedT m M n q ∧ C n ∧ C q
  obtain ⟨ord,hord⟩ := source_record_orders x src hx M hr
  have hc (d : Nat) : C (J d) := by
    obtain ⟨hf,k,hk⟩ := sector_label _ i d hi
    have hj := full_face_tree_lt x src hx M hr _ (by unfold Ext.nFaces; omega : sectorFace (srcN x) i d<Ext.nFaces (srcN x))
    let p := (ord (sectorFace (srcN x) i d)).index k
    have he := Labels.record_corner x src hx M hr (J d) hj p
    rw [(hord _ hf k).trans hk] at he
    refine ⟨hj,?_⟩
    rcases fin3_cases p with h|h|h
    · rw [h] at he; exact Or.inl he.symm
    · rw [h] at he; exact Or.inr (Or.inl he.symm)
    · rw [h] at he; exact Or.inr (Or.inr he.symm)
  have step (d : Nat) (hd : d<4) (h : sectorBit (BE.SW (srcN x) M) (srcN x) i d=true) :
      Reach R (J d) (J ((d+1)%4)) := by
    rcases sector_edge _ _ i d hi hd h with he|he
    · change Reach R (Labels.faceInTree x M _) (Labels.faceInTree x M _)
      rw [he]; exact .refl
    · exact reach_single ⟨source_adj_joined x src hx M hr _ _ he,hc d,hc _⟩
  have path (c d : Fin 4) (h : forwardArc (sectorBit (BE.SW (srcN x) M) (srcN x) i) c.val d.val=true) :
      Reach R (J c.val) (J d.val) := by
    exact flatten_walk (arc_reach (Reach R) J _ c d step h)
  apply FanGlue.fan_from_walk m M v _ _ (hc a.val)
  rcases ha with h|h
  · exact path a b h
  · exact reach_symm (fun p q (h : R p q) => ⟨Or.comm.mp h.1,h.2.2,h.2.1⟩) (path b a h)

#print axioms sector_fan
end ConvexUnfolding.SectionK.SourceSpokes
