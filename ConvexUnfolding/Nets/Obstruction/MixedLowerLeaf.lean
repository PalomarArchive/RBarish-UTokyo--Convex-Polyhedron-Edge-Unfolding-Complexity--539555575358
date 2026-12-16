module
public import ConvexUnfolding.Nets.Tables.BeforeD2RootStar
public import ConvexUnfolding.Nets.Tables.RootBaselineActual
public import ConvexUnfolding.Nets.TheoremT.ExteriorFieldGlue
public import ConvexUnfolding.Nets.TheoremT.ExteriorForwardRows

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

At either active baseline centre the decoded disk has exactly one cut
spoke. Its jump at the source root is the signed curvature of that leaf.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.MixedFaces
open Lean.Grind Std ConvexUnfolding.TriangleSemantics ConvexUnfolding.PlaneRigidity
open ConvexUnfolding.CanonicalTreeUnfolding ConvexUnfolding.RationalTreeDevelopment ConvexUnfolding.MaskPermutation ConvexUnfolding.MaskAdapter
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.SectionI ConvexUnfolding.SectionI.Ext ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionI.Fib ConvexUnfolding.SectionI.Fib.Hol ConvexUnfolding.SectionI.TheoremT
open ConvexUnfolding.SectionJ ConvexUnfolding.SectionJ.Registered ConvexUnfolding.SectionJ.Development
open ConvexUnfolding.SectionJ.TheoremT ConvexUnfolding.SectionJ.TheoremT.SourcePhase
open ConvexUnfolding.SectionJ.TheoremT.SourcePhase.ExteriorPorts
open ConvexUnfolding.SectionK.RootHelpers ConvexUnfolding.SectionK.RootCutGeometry
noncomputable section

def leafIndex (r w : Nat) := extEdgesLit.idxOf (edgeOf (L43.baseOf r) w)
abbrev leafData (r w : Nat) := let c := L43.baseOf r; let z := leafIndex r w
  z<2697 ∧ E0 z=edgeOf c w ∧ isPortB (E0 z)=false ∧
  ((I0 z).1=DF.lfE c w ∧ (I0 z).2=DF.lfE w c ∨ (I0 z).1=DF.lfE w c ∧ (I0 z).2=DF.lfE c w)

set_option maxRecDepth 14000 in
private theorem leaf_data (r : Nat) (hr : r<2) :
    let c := L43.baseOf r
    10≤c ∧ c<217 ∧ r∈DF.nbF c ∧ (r,c)∈baselineRows ∧
    ∀ w∈DF.nbF c, leafData r w := by
  intro c
  have chk : (DF.nbF c).all (fun w => decide (leafData r w))=true := by
    dsimp only [c]
    rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> decide +kernel
  refine ⟨?_,?_,?_,?_,fun w hw => of_decide_eq_true (List.all_eq_true.mp chk w hw)⟩
  all_goals dsimp only [c]; rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> decide +kernel

private theorem edge_cut_of_leaf_bit (N : Nat) (M : W) (r w : Nat) (hc : L43.baseOf r<285) (hw : w<285)
    (h : leafData r w) (hbit : bit M (extPos N (leafIndex r w))=false) : MC.Kmask N M (L43.baseOf r) w := by
  let z := leafIndex r w
  let c := L43.baseOf r
  let d := edgeOf c w
  have hz : z<2697 := h.1
  have eql : (extEdges N).getD z (0,0)=d := by
    rw [extEdges_getD N z hz,h.2.1]
    change (sh N (min c w),sh N (max c w))=(min c w,max c w)
    rw [sh_small (show min c w<285 by omega),sh_small (show max c w<285 by omega)]
  have hze : z<(extEdges N).length := by rw [extEdges_length]; exact hz
  have mem : d∈fullLabels N := (fullLabels_perm N).mem_iff.mpr (List.mem_append_left _
    (by rw [←eql,MC.getD_lt _ _ hze]; exact List.getElem_mem hze))
  have idx := List.idxOf_lt_length_of_mem mem
  refine ⟨extPos N z,?_,?_,hbit⟩
  · unfold extPos; rwa [eql]
  · unfold extPos; rw [eql,MC.getD_lt _ _ idx,List.getElem_idxOf idx]; rfl

private theorem leaf_retained {N : Nat} {M e : W} (hm : extPart 2697 (extPos N) M=e)
    (hd : decode N e=true) (r : Nat) (hr : r<2) (w : Nat) (hw : w∈DF.nbF (L43.baseOf r)) (hne : w≠r) :
    M.getD (extPos N (leafIndex r w)) false=true := by
  let c := L43.baseOf r
  obtain ⟨hc0,hc1,hroot,hmr,table⟩ := leaf_data r hr
  have hb := List.all_eq_true.mp ((decode_iff_beforeD2 N e).mp hd).2 (r,c) hmr
  have hc : (r==0 || r==1)=true := by rcases (show r=0 ∨ r=1 by omega) with rfl|rfl <;> decide
  simp only [hc,Bool.not_true,Bool.false_or,Bool.not_eq_true'] at hb
  have pos : edgeOf r c=edgeOf c r := by simp [edgeOf,Nat.min_comm,Nat.max_comm]
  have off : bit M (extPos N (leafIndex r r))=false := by
    change bitEdge N e (edgeOf r c)=false at hb
    rw [bitEdge_eq,pos,←hm] at hb
    unfold extPart at hb
    change bit (List.ofFn (fun k : Fin 2697 => bit M (extPos N k.val))) (leafIndex r r)=false at hb
    rw [bit_ofFn _ _ (table r hroot).1] at hb
    exact hb
  have he := edge_cut_of_leaf_bit N M r r (by omega) (by omega) (table r hroot) off
  have hu := HU.huniq_of_decode N M r (by omega) (hm.symm ▸ hd)
  cases hh : M.getD (extPos N (leafIndex r w)) false with
  | true => rfl
  | false =>
    have hw' := (DF.fixed_disk c hc0 hc1).2.2.1 w hw
    exact False.elim (hne (hu r w he (edge_cut_of_leaf_bit N M r w (by omega) hw' (table w hw) hh)))

def upperVertexField (N : Nat) (Z : Nat → Fin 3 → Q2) := CT.uOf (upperLabel N) Z

theorem upper_vertex_corner (N : Nat) (Z : Nat → Fin 3 → Q2) (q : Nat) (hq : q<1797) (k : Fin 3) :
    upperVertexField N Z q (upperLabel N q k)=Z q k := by
  have inj (a b : Fin 3) (h : upperLabel N q a=upperLabel N q b) : a=b := exterior_label_injective N q hq a b
    (by simpa only [upper_label_corners N q hq] using h)
  apply CT.uOf_corner
  exact ⟨fun h => (by decide : ¬(0:Fin 3)=1) (inj 0 1 h),fun h => (by decide : ¬(1:Fin 3)=2) (inj 1 2 h),
    fun h => (by decide : ¬(0:Fin 3)=2) (inj 0 2 h)⟩

theorem baseline_leaf_row (x : W) (src : BinarySource.Source) (e σ β : W)
    (hf : SectionJ.Fib.DecodedForward x src e σ β) (ord : Nat → Order) (U : Nat → Fin 3 → Q2)
    (s t : Triangle Rat) (o : SectionD.BinarySourceAssembly.Output) (href : Con.reference coeffHeight x=some o)
    (r : Nat) (hr : r<2) (q : Q2) :
    let N := srcN x
    let M := FwdC.fwd (Labels.mesh x) x e σ β
    let I := Labels.recordInput x M
    let P := refP o
    let c := L43.baseOf r
    let Z := exteriorFrameField s t x M ord U
    let u := upperVertexField N Z
    ExteriorOrderLabels x M ord →
    FieldGlued I.length (DeterministicTreeChecker.parent I) (DeterministicTreeChecker.left I) (DeterministicTreeChecker.right I) U →
    UpperStrain N P (refH o) u →
    det q (sub (u (DF.lfE r c) r) (u (DF.lfE c r) r)) =
        -(ReliefSelection.baselineRelief r (srcT x)*ReliefSelection.baselineRelief r (srcT x)/ReliefSelection.baselineFactor r)*dot q (sub (P r) (P c)) := by
  intro N M I P c Z u hord hU hs
  obtain ⟨hc0,hc1,hroot,_,table⟩ := leaf_data r hr
  have route := Labels.forward_route x src hf.1 e σ β hf.2.1 hf.2.2.1 hf.2.2.2.1 hf.2.2.2.2
  have hm := (forward_mask_parts x src e σ β hf).1
  have hP := actual_footprint coeffHeight x src hf.1 o href
  have hk := (fixed_gram N c hc0 hc1 P (refH o) hP u hs).trans
    (RootBaseline.actual_baseline_sum coeffHeight x src hf.1 o href r (by omega))
  have disk := DF.fixed_disk c hc0 hc1
  have glue (w : Nat) (hw : w∈DF.nbF c) (hne : w≠r) :
      u (DF.lfE c w) c=u (DF.lfE w c) c ∧ u (DF.lfE c w) w=u (DF.lfE w c) w := by
    obtain ⟨hz,_,np,faces⟩ := table w hw
    let z := leafIndex r w
    have hb := leaf_retained hm hf.2.1 r hr w hw hne
    obtain ⟨hl,a,b,_,ha,hb'⟩ := fixed_incident_corners N c hc0 hc1 w hw _ (Or.inl rfl)
    obtain ⟨hr',d,f,_,hd,he⟩ := fixed_incident_corners N c hc0 hc1 w hw _ (Or.inr rfl)
    have eq (i j : Fin 3) (label : upperLabel N (DF.lfE c w) i=upperLabel N (DF.lfE w c) j) :
        Z (DF.lfE c w) i=Z (DF.lfE w c) j := by
      have e1 : Labels.labelAt ((extFaces N).getD (DF.lfE c w) (0,0,0)) i=
          Labels.labelAt ((extFaces N).getD (DF.lfE w c) (0,0,0)) j := by
        simpa only [upper_label_corners N _ (show DF.lfE c w<1797 by omega),upper_label_corners N _ (show DF.lfE w c<1797 by omega)] using label
      have usingEdge (k n : Fin 3) (e1 : Labels.labelAt ((extFaces N).getD (I0 z).1 (0,0,0)) k=
          Labels.labelAt ((extFaces N).getD (I0 z).2 (0,0,0)) n) : Z (I0 z).1 k=Z (I0 z).2 n :=
        congrArg (pullVector s t) (exterior_order_field_shared x src hf.1 M route U hU ord hord z hz np hb k n e1)
      rcases faces with ⟨af,bf⟩|⟨af,bf⟩
      · exact (af ▸ bf ▸ usingEdge i j (by rwa [af,bf]))
      · exact (af ▸ bf ▸ usingEdge j i (by rw [af,bf]; exact e1.symm)).symm
    have eqVertex (v : Nat) (i j : Fin 3) (hi : upperLabel N (DF.lfE c w) i=v) (hj : upperLabel N (DF.lfE w c) j=v) : u (DF.lfE c w) v=u (DF.lfE w c) v := by
      calc
        _ = Z (DF.lfE c w) i := hi ▸ upper_vertex_corner N Z _ (by omega) i
        _ = Z (DF.lfE w c) j := eq i j (hi.trans hj.symm)
        _ = _ := (hj ▸ upper_vertex_corner N Z _ (by omega) j).symm
    exact ⟨eqVertex c a d ha hd,eqVertex w b f hb' he⟩
  have cut (v p : Q2) : Phi P u DF.lfE v p c r = -qS P u DF.lfE DF.nbF [c] v p := by
    have h := star_sum P u DF.lfE v p c (DF.nbF c) disk.2.1
    have eq (w : Nat) (hw : w∈DF.nbF c) : Phi P u DF.lfE v p c w=if w=r then Phi P u DF.lfE v p c r else 0 := by
      by_cases he : w=r
      · simp [he]
      · obtain ⟨a,b⟩ := glue w hw he
        simpa only [he,ite_false] using hinge_zero P u DF.lfE v p c w a b
    rw [lsum_congr _ _ _ eq,lsum_ite_eq _ disk.1 r,if_pos hroot] at h
    simpa only [qS,lsum,Rat.add_zero,Rat.neg_mul] using h
  have comp : EdgeCompat P u DF.lfE c r := by
    have side (f : Nat) (h : f=DF.lfE c r ∨ f=DF.lfE r c) := fixed_incident_corners N c hc0 hc1 r hroot f h
    obtain ⟨hl,a,b,ab,ac,br⟩ := side _ (Or.inl rfl)
    obtain ⟨hd,d,g,dg,dc,gr⟩ := side _ (Or.inr rfl)
    have non := hinge_length_nonzero _ _ _ (hingeView_nondegenerate _ a b ab (upper_nondegenerate N P hP _ hl))
    apply compat_of_strain _ _ _ (refH o) c r (by simpa only [hingeView,corner_upper,ac,br] using non)
    · simpa only [ac,br] using hs _ hl a b
    · simpa only [dc,gr] using hs _ hd d g
  have res := FwdR.lemma611_row_y P u DF.lfE DF.nbF [c] c r cut comp q
  simpa only [qS,lsum,Rat.add_zero,hk,Rat.neg_mul] using res

#print axioms baseline_leaf_row
end
end ConvexUnfolding.SectionK.MixedFaces
