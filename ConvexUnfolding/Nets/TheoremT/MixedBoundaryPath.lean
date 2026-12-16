module
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryFlags
public import ConvexUnfolding.Nets.TheoremT.MixedBoundaryTransfer
public import ConvexUnfolding.Nets.TheoremT.ExteriorSupportingLine

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The actual signed boundary crossing along one or two retained hinges
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskAdapter ConvexUnfolding.MaskPermutation
open ConvexUnfolding.SectionG.LabelGluing
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Interface ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionI.TheoremT ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.FwdK
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Development ConvexUnfolding.SectionJ.TheoremT
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase
noncomputable section

private theorem in_face (t : Triangle Rat) (i : Fin 3) : Closed t (corner t i) := by
  apply ExteriorSAT.closed_corner
  rcases fin3_cases i with rfl|rfl|rfl <;> simp [corners3,corner]

theorem protected_by_ports (x : W) (src : BinarySource.Source) (e σ β : W)
    (hfwd : SectionJ.Fib.DecodedForward x src e σ β) (X Lay : SectionJ.Fib.RLayout)
    (V : SectionJ.Fib.RField) (C Γ : Rat)
    (hD : SectionJ.Fib.TDataRef x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (hBody : FacePairs.BodyBound x (FwdC.fwd (Labels.mesh x) x e σ β) X Lay V C Γ)
    (hC : C<sideGap x)
    (k g : Nat) (hk : k=0 ∨ k=1 ∨ k=4) (hg : g<561)
    (plans : hasBoundary k g 0=true ∨ (k<2 ∧ hasBoundary k g (2-k)=true ∧ hasBoundary (1-k) g 0=true)) :
    let N := srcN x
    let M := FwdC.fwd (Labels.mesh x) x e σ β
    let fi := Labels.faceInTree x M
    let j := exteriorTreeFace x M g
    (∀ b, (b=0 ∨ b=1 ∨ b=4) → decide (b=4)≠inBOf N e g →
      ClosedApart (X (exteriorTreeFace x M (bridgeFace (capPort b)))) (X j)) →
    ¬Strong.PairClasses.SameAsm N e (FwdB2.mfOf (Labels.mesh x) M (fi (boundaryFace N k)))
      (FwdB2.mfOf (Labels.mesh x) M j) → ClosedApart (X (fi (boundaryFace N k))) (X j) := by
  intro N M fi j ports separated
  let q := g+(2*N+1)
  obtain ⟨ord,χ,hχ,glue,rows⟩ := actual_boundary_crossing x src e σ β hfwd X Lay V C Γ hD hBody hC
  let A := fun f (c : Fin 3) => corner (X (fi f)) ((ord f).index c)
  change BoundaryGlued N A at glue
  have route := Labels.forward_route x src hfwd.1 e σ β hfwd.2.1 hfwd.2.2.1 hfwd.2.2.2.1 hfwd.2.2.2.2
  have hg' : g<1797 := by omega
  have flag := boundary_flag x src hfwd.1 M route e hfwd.2.1 k g hk hg' separated
  obtain ⟨_,_,_,_,cw,_⟩ := hD.to_data
  have cc (f : Nat) (hf : f<nFaces N) := (cw (fi f) (full_face_tree_lt x src hfwd.1 M route f hf)).1
  have qvalid : q<nFaces N := by dsimp [q,nFaces]; omega
  have corner_in (f : Nat) (c : Fin 3) : Closed (X (fi f)) (A f c) := in_face _ _
  have cross (b : Nat) (hb : b=0 ∨ b=1 ∨ b=4) (h : Fin 3) (checked : hasBoundary b g h.val=true)
      (t : Nat) (ht : t<nFaces N) (ha : Closed (X (fi t)) (A (boundaryFace N b) h))
      (hd : Closed (X (fi t)) (A (boundaryFace N b) (ccNext h)))
      (dap : ClosedApart (X (fi t)) (X j)) : ClosedApart (X (fi (boundaryFace N b))) (X j) := by
    obtain ⟨v,vm,vh⟩ := List.any_eq_true.mp checked
    have vl : v<3 := by simp at vm; omega
    have vv : (b,g,h.val,v)∈boundaryWitnesses := List.contains_iff_mem.mp vh
    let vr : Fin 3 := ⟨v,vl⟩
    have rr := rows b g h.val vr hb hg vv
    exact fixed_cross_transfer _ _ (X j) (ord (boundaryFace N b)) h (A q vr) χ hχ (cc t ht) (cc q qvalid)
      ha hd (corner_in q vr) (rr h).1 (fun n => (rr n).2) dap
  have protect_port (b : Nat) (hb : b=0 ∨ b=1 ∨ b=4) (flag' : decide (b=4)≠inBOf N e g)
      (checked : hasBoundary b g 0=true) : ClosedApart (X (fi (boundaryFace N b))) (X j) := by
    obtain ⟨hc,_,_,hcapp⟩ := cap_codes N b hb
    let c := capPort b
    let z := bridgeFace c+(2*N+1)
    have zvalid : z<nFaces N := by
      have upper := SectionH.CountingExterior.ExteriorDecode.port_faces_upper c hc
      change bridgeFace c<561 at upper
      dsimp only [z,nFaces]; omega
    obtain ⟨g0,g1⟩ := glue.1 c hc
    change A (portFace N c) 0=A z 0 at g0
    change A (portFace N c) 1=A z 2 at g1
    rw [hcapp] at g0 g1
    apply cross b hb 0 checked z zvalid
    · rw [g0]; exact corner_in z 0
    · change Closed (X (fi z)) (A (boundaryFace N b) 1)
      rw [g1]; exact corner_in z 2
    · exact ports b hb flag'
  rcases plans with direct|⟨small,first,second⟩
  · exact protect_port k hk flag direct
  · have flag' : decide (1-k=4)≠inBOf N e g := by
      rw [show decide (1-k=4)=decide (k=4) by simp [show 1-k≠4 by omega,show k≠4 by omega]]
      exact flag
    have other := protect_port (1-k) (by omega) flag' second
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · apply cross 0 (by omega) 2 first 1 (by unfold nFaces; omega)
      · change Closed (X (fi 1)) (A 0 2); rw [glue.2.2]; exact corner_in 1 2
      · change Closed (X (fi 1)) (A 0 0); rw [glue.2.1]; exact corner_in 1 1
      · exact other
    · apply cross 1 (by omega) 1 first 0 (by unfold nFaces; omega)
      · change Closed (X (fi 0)) (A 1 1); rw [←glue.2.1]; exact corner_in 0 0
      · change Closed (X (fi 0)) (A 1 2); rw [←glue.2.2]; exact corner_in 0 2
      · exact other

#print axioms protected_by_ports
end
end ConvexUnfolding.SectionK.MixedFaces
