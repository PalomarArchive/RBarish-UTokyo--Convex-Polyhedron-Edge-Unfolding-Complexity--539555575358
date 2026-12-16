module

public import ConvexUnfolding.Nets.Exterior.ExteriorDecode

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Access to the outer ports and lower rim from the full tree

Follow a full-tree path from source face zero. After the path enters a
selected face set, its component label is constant until it leaves.
Every entry is either an outer port or a crossing non-port edge.
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.Saturation
open ConvexUnfolding.ConnectedDevelopment ConvexUnfolding.SectionG.ReachTools
  ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
  ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
  ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
  ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData

private theorem cover_full_region (N : Nat) (hN : 1≤N) (e s : List Bool)
    (htree : FullTree N 1797 2697 (extEnds N) e s) (V : Nat → Bool) (k : Nat) (mark : Nat → Nat)
    (hs : stableB (selEdges N e V) (labels 1797 (selEdges N e V))=true)
    (hport : ∀ c, c<3 → V (poFace N c)=true → ∃ a, a<k ∧ mark a=poFace N c)
    (hcross : ∀ x, x<2697 → isPortB (E0 x)=false → ∀ a b, Joins (I0 x) a b →
      V a≠true → V b=true → ∃ z, z<k ∧ mark z=b)
    (q : Nat) (hq : q<1797) (hv : V q=true) :
    ∃ a, a<k ∧ labAt (labels 1797 (selEdges N e V)) (mark a)=
      labAt (labels 1797 (selEdges N e V)) q := by
  let base := 2*N+1
  let lab := labels 1797 (selEdges N e V)
  let good (v : Nat) : Prop := ∀ j, v=j+base → V j=true →
    ∃ a, a<k ∧ labAt lab (mark a)=labAt lab j
  have step (u v : Nat) (hu : good u) (hedge : FullAdj N 2697 (extEnds N) e s u v) :
      good v := by
    intro j hj hvj
    have hbase : base=2*N+1 := rfl
    rcases hedge with ⟨x,hx,hbit,hjoin⟩|hsrc
    · by_cases hp : ∃ c, c<3 ∧ x=port N c
      · obtain ⟨c,hc,rfl⟩ := hp
        rw [extEnds_port N c hN hc] at hjoin
        have hpf : portFace N c<base := by
          unfold portFace base
          split <;> (try split) <;> omega
        have he : poFace N c=j := by
          rw [poFace_eq N hN c hc]
          rcases hjoin with ⟨_,h⟩|⟨h,_⟩ <;> change _=v at h <;> omega
        obtain ⟨a,ha,hface⟩ := hport c hc (by rw [he]; exact hvj)
        exact ⟨a,ha,congrArg (labAt lab) (hface.trans he)⟩
      · have hnp := nonport_of_ne N x hx (fun c hc he => hp ⟨c,hc,he⟩)
        have hpi := isPortIdx_of_ne N (fun c hc he => hp ⟨c,hc,he⟩)
        rw [extEnds_nonport N x hx hnp] at hjoin
        have inside (a b : Nat) (hj' : Joins (I0 x) a b) (hu' : a+base=u) (he : b=j) :
            ∃ z, z<k ∧ labAt lab (mark z)=labAt lab j := by
          subst j
          by_cases hVa : V a=true
          · obtain ⟨z,hz,hle⟩ := hu a hu'.symm hVa
            have hadj : Adj (selEdges N e V) a b := by
              rcases hj' with ⟨h0,h1⟩|⟨h0,h1⟩
              · have hm := sel_of N e V x hx hbit hnp hpi (by rw [h0]; exact hVa) (by rw [h1]; exact hvj)
                exact Or.inl (by simpa only [←h0,←h1,Prod.eta] using hm)
              · have hm := sel_of N e V x hx hbit hnp hpi (by rw [h0]; exact hvj) (by rw [h1]; exact hVa)
                exact Or.inr (by simpa only [←h0,←h1,Prod.eta] using hm)
            exact ⟨z,hz,hle.trans (stable_adj hs _ _ hadj)⟩
          · obtain ⟨z,hz,hface⟩ := hcross x hx hnp a b hj' hVa hvj
            exact ⟨z,hz,congrArg (labAt lab) hface⟩
        rcases hjoin with ⟨h0,h1⟩|⟨h0,h1⟩
        · exact inside _ _ (Or.inl ⟨rfl,rfl⟩) h0 (by change (I0 x).2+base=v at h1; omega)
        · exact inside _ _ (Or.inr ⟨rfl,rfl⟩) h1 (by change (I0 x).1+base=v at h0; omega)
    · have hb := (gadj_bound hsrc).2
      change v=j+(2*N+1) at hj
      omega
  have propagate {v : Nat} (hr : Reach (FullAdj N 2697 (extEnds N) e s) 0 v) : good v := by
    induction hr with
    | refl => intro j h; change 0=j+(2*N+1) at h; omega
    | step _ he ih => exact step _ _ ih he
  exact propagate (htree.2 (q+base) (by dsimp [base]; omega)) q rfl hv

theorem fullTree_port_labels (N : Nat) (hN : 1≤N) (e s : List Bool)
    (htree : FullTree N 1797 2697 (extEnds N) e s)
    (hA : stableB (selEdges N e allV) (labels 1797 (selEdges N e allV))=true)
    (q : Nat) (hq : q<1797) :
    ∃ c, c<3 ∧ labAt (labels 1797 (selEdges N e allV)) (poFace N c)=
      labAt (labels 1797 (selEdges N e allV)) q := by
  apply cover_full_region N hN e s htree allV 3 (poFace N) hA _ _ q hq (by simp [allV,hq])
  · intro c hc _; exact ⟨c,hc,rfl⟩
  · intro x hx hnp a b hj hVa _
    obtain ⟨h0,_,hr⟩ := inc_spec x hx
    rcases hr with ⟨hp,_⟩|⟨_,_,h1,_,_,_⟩
    · exact nomatch hnp.symm.trans hp
    · have ha : a<1797 := by rcases hj with ⟨u,_⟩|⟨_,u⟩ <;> omega
      exact False.elim (hVa (by simp [allV,ha]))

theorem fullTree_rim_labels (N : Nat) (hN : 1≤N) (e s : List Bool)
    (htree : FullTree N 1797 2697 (extEnds N) e s)
    (hL : stableB (selEdges N e lowerV) (labels 1797 (selEdges N e lowerV))=true)
    (q : Nat) (hq : q<1797) (hl : lowerV q=true) :
    ∃ a, a<6 ∧ labAt (labels 1797 (selEdges N e lowerV)) (lowerRim N a)=
      labAt (labels 1797 (selEdges N e lowerV)) q := by
  apply cover_full_region N hN e s htree lowerV 6 (lowerRim N) hL _ _ q hq hl
  · intro c hc hv
    rw [poFace_eq N hN c hc] at hv
    have huh := port_faces_upper c hc
    simp [lowerV,show ¬561≤(I0 (portIdx c)).1 by omega] at hv
  · intro x hx hnp a b hj hVa hVb
    obtain ⟨h0,_,hr⟩ := inc_spec x hx
    rcases hr with ⟨hp,_⟩|⟨_,hlt,h1,_,hrim,hnrim⟩
    · exact nomatch hnp.symm.trans hp
    · have ha0 : a<1797 := by rcases hj with ⟨u,_⟩|⟨_,u⟩ <;> omega
      have ha : a<561 := by
        apply Nat.lt_of_not_ge
        intro hlo
        exact hVa (by simp [lowerV,hlo,ha0])
      simp only [lowerV,Bool.and_eq_true,decide_eq_true_eq] at hVb
      have hb : 561≤b := hVb.1
      have he : (I0 x).2=b := by rcases hj with ⟨_,v⟩|⟨u,v⟩ <;> omega
      have hri : isRimB (E0 x)=true := by
        cases hk : isRimB (E0 x)
        · rcases hnrim hk with h|h <;> rcases hj with ⟨u,v⟩|⟨u,v⟩ <;> omega
        · rfl
      obtain ⟨z,hz,hez⟩ := (isRimB_iff _).mp hri
      exact ⟨z,hz,by rw [lowerRim,rimIdx_of N z x hx hez,locEnds_nonport N x hx hnp,he]⟩

#print axioms fullTree_rim_labels
#print axioms fullTree_port_labels
end ConvexUnfolding.SectionK.Saturation
