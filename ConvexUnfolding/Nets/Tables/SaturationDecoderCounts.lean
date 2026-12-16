module
public import ConvexUnfolding.Nets.Tables.SaturationLocalForests
public import ConvexUnfolding.Nets.Tables.SaturationRegions

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# The actual decoder's edge and component counts after H1

All hypotheses on individual subsets of the retained forest are derived
from the accepted full tree and the guard-disconnection conclusion of H1.
The port distinction and lower rim assignment are separate conclusions.
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.Saturation
open ConvexUnfolding.SectionC
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.SectionH.CountingExterior ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.DecodePython
open ConvexUnfolding.SectionI.ExteriorTest.PyBlueprintData
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.ConnectedDevelopment
open ConvexUnfolding.SectionI

def FaceSetShape (ff : List Nat) (k : Nat) : Prop :=
  ff.Nodup ∧ ff.length=k ∧ ∀ q∈ff, q<1797

theorem window_shape (w : Nat × Nat) (h : w.1+w.2≤1797) : FaceSetShape (windowFaces w) w.2 := by
  refine ⟨List.nodup_range' 1,List.length_range',?_⟩
  intro v hv
  obtain ⟨i,hi,hv⟩ := List.mem_range'.mp hv
  simp only [Nat.one_mul] at hv
  omega

theorem shapes_of_windows (ws : List (Nat × Nat)) (k : Nat)
    (h : ws.all (fun w => decide (w.2=k ∧ w.1+w.2≤1797))=true) :
    ∀ ff ∈ ws.map windowFaces, FaceSetShape ff k := by
  intro ff hf
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hl,hu⟩ := of_decide_eq_true (List.all_eq_true.mp h w hw)
  rw [←hl]
  exact window_shape w hu

theorem guard_shapes : ∀ ff ∈ pyGuardFaces, FaceSetShape ff 137 := by
  rw [←guardWindows_faces]
  exact shapes_of_windows _ _ (by decide +kernel)

theorem baseline_shapes : ∀ ff ∈ pyBaselineFaces, FaceSetShape ff 3 := by
  rw [←baselineWindows_faces]
  exact shapes_of_windows _ _ (by decide +kernel)

def GuardPairsDisconnected (e : List Bool) : Prop :=
  ∀ ff ∈ pyGuardFaces, ∃ u ∈ ff, ∃ v ∈ ff, ¬Reach (Adj (pySel e ff)) u v

theorem positive_piece_bound (ff : List Nat) (e : List Bool) {r : List Nat}
    (hr : ufRun (List.range 1797) (pySel e ff)=some r) (hf : FaceSetShape ff 3) :
    (pySel e ff).length ≤ 2 := by
  obtain ⟨hnd,hl,hw⟩ := hf
  cases ff with
  | nil => simp at hl
  | cons u us =>
    have h := one_component_bound _ _ r hnd hw (local_ends_inside _ e) hr
      (u:=u) (by simp)
    omega

theorem saturated_pieces (N : Nat) (hN : 1≤N) (e s : List Bool)
    (he : e.length=2697) (hs : s.length=3*N)
    (ht : FullTree N 1797 2697 (extEnds N) e s)
    (hH : GuardPairsDisconnected e) :
    required0.all (bitEdge N e)=true ∧ e.count true=1797 ∧ s.count true=2*N ∧
      (∀ ff ∈ pyGuardFaces, (pySel e ff).length=135) ∧
      (∀ ff ∈ pyBaselineFaces, (pySel e ff).length=2) := by
  apply decoder_piece_saturation N e s he ht.1 (source_count_le_of_fullTree N hN s e hs he ht)
  · intro ff hff
    obtain ⟨hnd,hl,hvs⟩ := guard_shapes ff hff
    obtain ⟨u,hu,v,hv,hnc⟩ := hH ff hff
    obtain ⟨r,hr⟩ := local_union_of_fullTree N hN s e hs he ht ff hvs
    have h := disconnected_component_bound ff _ r hnd hvs (local_ends_inside ff e) hr hu hv hnc
    omega
  · intro ff hff
    have hf := baseline_shapes ff hff
    obtain ⟨r,hr⟩ := local_union_of_fullTree N hN s e hs he ht ff hf.2.2
    exact positive_piece_bound ff e hr hf

theorem retainedCounts_ids (e : List Bool) :
    retainedCounts e pyGuardFaces=guardIds.map (fun ids => ids.countP (bit e)) ∧
    retainedCounts e pyBaselineFaces=baselineIds.map (fun ids => ids.countP (bit e)) := by
  rw [←guardWindows_faces,←baselineWindows_faces,retained_counts_windows,retained_counts_windows,
    guardIds_windows,baselineIds_windows]
  exact ⟨rfl,rfl⟩

def Region.components : Region → Nat
  | .upper => 3
  | .lower => 6
  | .exterior => 3

theorem region_shape (a : Region) : a.faces.Nodup ∧ a.faces.length=a.edges+a.components ∧
    ∀ v∈a.faces, v<1797 := by
  rw [←regionFaces]
  have h : a.window.1+a.window.2≤1797 ∧ a.window.2=a.edges+a.components := by
    cases a <;> decide +kernel
  have hw := window_shape a.window h.1
  exact ⟨hw.1,hw.2.1.trans h.2,hw.2.2⟩

def Region.predicate : Region → Nat → Bool
  | .upper => upperV
  | .lower => lowerV
  | .exterior => allV

theorem region_filter (a : Region) : (List.range 1797).filter a.predicate = a.faces := by
  cases a
  · exact filter_upper
  · exact filter_lower
  · exact filter_all

theorem region_pred_lt (a : Region) : ∀ v, a.predicate v=true → v<1797 := by
  cases a
  · exact upperV_lt
  · exact lowerV_lt
  · exact allV_lt

theorem decoder_forest_counts (N : Nat) (hN : 1≤N) (e s : List Bool)
    (he : e.length=2697) (hs : s.length=3*N)
    (ht : FullTree N 1797 2697 (extEnds N) e s)
    (hH : GuardPairsDisconnected e) :
    required0.all (bitEdge N e)=true ∧ e.count true=1797 ∧ s.count true=2*N ∧
    (∀ g∈FixedGuardData.guards, treeParts 1797 (inGuard g) (selEdges N e (inGuard g))=some 2) ∧
    (∀ b∈baselineRows, treeParts 1797 (inBaseline b) (selEdges N e (inBaseline b))=some 1) ∧
    (∀ a : Region, treeParts 1797 a.predicate (selEdges N e a.predicate)=some a.components) := by
  obtain ⟨hreq,hcount,hsc,hg,hb⟩ := saturated_pieces N hN e s he hs ht hH
  refine ⟨hreq,hcount,hsc,?_,?_,?_⟩
  · intro g h
    let ff := (List.range 1797).filter (inGuard g)
    have hm : ff∈pyGuardFaces := by rw [←guard_faces_py]; exact List.mem_map.mpr ⟨g,h,rfl⟩
    obtain ⟨hnd,hl,hw⟩ := guard_shapes ff hm
    obtain ⟨r,hr⟩ := local_union_of_fullTree N hN s e hs he ht ff hw
    rw [Ext.selEdges_eq,tp_py e _ (inGuard_lt g)]
    exact local_tree_count ff e r hw hnd hr 2 (by rw [hg ff hm,hl])
  · intro b h
    let ff := (List.range 1797).filter (inBaseline b)
    have hm : ff∈pyBaselineFaces := by rw [←baseline_faces_py]; exact List.mem_map.mpr ⟨b,h,rfl⟩
    obtain ⟨hnd,hl,hw⟩ := baseline_shapes ff hm
    obtain ⟨r,hr⟩ := local_union_of_fullTree N hN s e hs he ht ff hw
    rw [Ext.selEdges_eq,tp_py e _ (inBaseline_lt b)]
    exact local_tree_count ff e r hw hnd hr 1 (by rw [hb ff hm,hl])
  · intro a
    have hreq' : ∀ i∈requiredIds, bit e i=true := by
      rw [←requiredIds_labels]
      intro i hi
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hi
      have hm := List.all_eq_true.mp required_py.2.1 d hd
      simpa only [Ext.bitEdge_eq] using List.all_eq_true.mp hreq d (by simpa using hm)
    have hgid : ∀ ids∈guardIds, ids.countP (bit e)=135 := by
      intro ids hi
      have hm : ids.countP (bit e)∈retainedCounts e pyGuardFaces := by
        rw [(retainedCounts_ids e).1]; exact List.mem_map.mpr ⟨ids,hi,rfl⟩
      obtain ⟨f,hf,h⟩ := List.mem_map.mp hm
      exact h.symm.trans (hg f hf)
    have hbid : ∀ ids∈baselineIds, ids.countP (bit e)=2 := by
      intro ids hi
      have hm : ids.countP (bit e)∈retainedCounts e pyBaselineFaces := by
        rw [(retainedCounts_ids e).2]; exact List.mem_map.mpr ⟨ids,hi,rfl⟩
      obtain ⟨f,hf,h⟩ := List.mem_map.mp hm
      exact h.symm.trans (hb f hf)
    obtain ⟨hnd,hl,hw⟩ := region_shape a
    obtain ⟨r,hr⟩ := local_union_of_fullTree N hN s e hs he ht a.faces hw
    rw [Ext.selEdges_eq,tp_py e a.predicate (region_pred_lt a),region_filter]
    exact local_tree_count a.faces e r hw hnd hr _ (by rw [region_edge_count a e hreq' hgid hbid,hl])

#print axioms decoder_forest_counts
end ConvexUnfolding.SectionK.Saturation
