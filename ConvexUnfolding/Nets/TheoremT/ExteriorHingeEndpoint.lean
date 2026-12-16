module

public import ConvexUnfolding.Nets.TheoremT.ExteriorHingeSheets
public import ConvexUnfolding.Nets.TheoremT.ExteriorAtlasSheetRank
public import ConvexUnfolding.Nets.TheoremT.ExteriorHinges

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# One consistent template chart and the literal retained hinge endpoints
-/

@[expose] public section
namespace ConvexUnfolding.SectionK.ExteriorAtlas
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionK.ExteriorGrid

theorem coherent_charts (P : Nat → Q2) (N : Nat) (e : W) (hP : FootprintAt P N) (hd : decode N e=true) :
    ∃ sheet : Nat → Fin 7, ∀ f, f<1797 →
      ((sheet f).val=6 ↔ f<561) ∧ ((sheet f).val<6 → OnLowerSheet N e f (sheet f).val) ∧
      ∀ k : Fin 3, let w := Labels.labelAt (F0 f) k
        tableCorner P N e f k=imageQ (sheet f).val (fpPt w) := by
  classical
  let T := fun f (hf : f<1797) => table_corner_sheet_rank P N e hP hd f hf
  let sheet := fun f => if hf : f<1797 then Classical.choose (T f hf) else 0
  refine ⟨sheet,?_⟩
  intro f hf
  have h := Classical.choose_spec (T f hf)
  simp only [sheet,dif_pos hf]
  refine ⟨h.1,h.2.1,?_⟩
  intro k
  obtain ⟨hv,_,he⟩ := h.2.2 k
  rw [he,(valid_rank _ _ hv).2,relative_image _ _ (slot_label_bound hv)]

set_option maxRecDepth 4096 in
theorem original_hinge_corners (P : Nat → Q2) (N : Nat) (e : W) (hd : decode N e=true)
    (x : Nat) (hx : x<2697) (hn : isPortB (E0 x)=false)
    (hm : ((I0 x).1,(I0 x).2,X1H.hingeLab N e (layoutOf P N e) x)∈selectedHinges N e (layoutOf P N e))
    (u : Nat) (hu : u=(X1H.hingeLab N e (layoutOf P N e) x).1 ∨ u=(X1H.hingeLab N e (layoutOf P N e) x).2) :
    ∃ (k l : Fin 3) (w : Nat), (w=(E0 x).1 ∨ w=(E0 x).2) ∧ Labels.labelAt (F0 (I0 x).1) k=w ∧
      Labels.labelAt (F0 (I0 x).2) l=w ∧ lP P N (layoutOf P N e) u=tableCorner P N e (I0 x).1 k ∧
      lP P N (layoutOf P N e) u=tableCorner P N e (I0 x).2 l := by
  obtain ⟨hfg,hg⟩ := exterior_index_bounds x hx hn
  have hf : (I0 x).1<1797 := by omega
  obtain ⟨⟨a,b,ha,hb,_,ea,eb⟩,⟨c,d,hc,hd',_,ec,ed⟩⟩ := hinge_corners P N e hd _ hm
  have which : ∃ k l : Fin 3,
      Labels.labelAt (lface (layoutOf P N e) (I0 x).1) k=u ∧ Labels.labelAt (lface (layoutOf P N e) (I0 x).2) l=u := by
    rcases hu with rfl|rfl
    · exact ⟨⟨a,ha⟩,⟨c,hc⟩,by rw [labelAt_HGTcorner]; exact ea,by rw [labelAt_HGTcorner]; exact ec⟩
    · exact ⟨⟨b,hb⟩,⟨d,hd'⟩,by rw [labelAt_HGTcorner]; exact eb,by rw [labelAt_HGTcorner]; exact ed⟩
  obtain ⟨k,l,ek,el⟩ := which
  have ho := congrArg (lorig N (layoutOf P N e)) (ek.trans el.symm)
  rw [table_corner_origin P N e _ hf k,table_corner_origin P N e _ hg l] at ho
  have he := exterior_common_corner N x hx hn k l ho
  rw [X1H.extFaces_getD N _ hf,labelAt_shift] at he
  rw [X1H.extFaces_getD N _ hf,X1H.extFaces_getD N _ hg,labelAt_shift,labelAt_shift] at ho
  refine ⟨k,l,_,he.imp (fun h => sh_eq.mp h) (fun h => sh_eq.mp h),rfl,(sh_eq.mp ho).symm,?_,?_⟩
  · change lP P N (layoutOf P N e) u=lP P N (layoutOf P N e) _
    rw [ek]
  · change lP P N (layoutOf P N e) u=lP P N (layoutOf P N e) _
    rw [el]

theorem retained_chart_endpoint_nonport (P : Nat → Q2) (N : Nat) (e : W) (hd : decode N e=true)
    (sheet : Nat → Fin 7)
    (hs : ∀ f, f<1797 → ((sheet f).val=6 ↔ f<561) ∧ ((sheet f).val<6 → OnLowerSheet N e f (sheet f).val) ∧
      ∀ k : Fin 3, tableCorner P N e f k=imageQ (sheet f).val (fpPt (Labels.labelAt (F0 f) k)))
    (h : Nat × Nat × Nat × Nat) (hmem : h∈selectedHinges N e (layoutOf P N e)) :
    ∃ x, x<2697 ∧ isPortB (E0 x)=false ∧ h.1=(I0 x).1 ∧ h.2.1=(I0 x).2 ∧
      (((sheet h.1).val=6 ∧ (sheet h.2.1).val=6) ∨
       ((sheet h.1).val<6 ∧ sheet h.1=sheet h.2.1) ∨
       ((sheet h.1).val=6 ∧ (sheet h.2.1).val<6 ∧ E0 x=rimEdge (sheet h.2.1).val)) ∧
      ∀ u, u=h.2.2.1 ∨ u=h.2.2.2 → ∃ w, (w=(E0 x).1 ∨ w=(E0 x).2) ∧
        lP P N (layoutOf P N e) u=imageQ (sheet h.1).val (fpPt w) ∧
        lP P N (layoutOf P N e) u=imageQ (sheet h.2.1).val (fpPt w) := by
  obtain ⟨x,hx,_,hn,rfl,hcases⟩ := retained_sheet_cases P N e hd sheet (fun f hf => ⟨(hs f hf).1,(hs f hf).2.1⟩) h hmem
  refine ⟨x,hx,hn,rfl,rfl,hcases,?_⟩
  intro u hu
  obtain ⟨k,l,w,he,hw,hw',hp,hp'⟩ := original_hinge_corners P N e hd x hx hn hmem u hu
  refine ⟨w,he,?_,?_⟩
  · rw [hp,(hs _ (inc_spec x hx).1).2.2 k,hw]
  · rw [hp',(hs _ (exterior_index_bounds x hx hn).2).2.2 l,hw']

theorem retained_chart_endpoint (P : Nat → Q2) (N : Nat) (e : W) (hd : decode N e=true)
    (sheet : Nat → Fin 7)
    (hs : ∀ f, f<1797 → ((sheet f).val=6 ↔ f<561) ∧ ((sheet f).val<6 → OnLowerSheet N e f (sheet f).val) ∧
      ∀ k : Fin 3, tableCorner P N e f k=imageQ (sheet f).val (fpPt (Labels.labelAt (F0 f) k)))
    (h : Nat × Nat × Nat × Nat) (hmem : h∈selectedHinges N e (layoutOf P N e)) :
    ∃ x, x<2697 ∧ h.1=(I0 x).1 ∧ h.2.1=(I0 x).2 ∧
      (((sheet h.1).val=6 ∧ (sheet h.2.1).val=6) ∨
       ((sheet h.1).val<6 ∧ sheet h.1=sheet h.2.1) ∨
       ((sheet h.1).val=6 ∧ (sheet h.2.1).val<6 ∧ E0 x=rimEdge (sheet h.2.1).val)) ∧
      ∀ u, u=h.2.2.1 ∨ u=h.2.2.2 → ∃ w, (w=(E0 x).1 ∨ w=(E0 x).2) ∧
        lP P N (layoutOf P N e) u=imageQ (sheet h.1).val (fpPt w) ∧
        lP P N (layoutOf P N e) u=imageQ (sheet h.2.1).val (fpPt w) := by
  obtain ⟨x,hx,_,hf,hg,hc,he⟩ := retained_chart_endpoint_nonport P N e hd sheet hs h hmem
  exact ⟨x,hx,hf,hg,hc,he⟩

#print axioms retained_chart_endpoint_nonport
#print axioms retained_chart_endpoint
#print axioms coherent_charts
end ConvexUnfolding.SectionK.ExteriorAtlas
