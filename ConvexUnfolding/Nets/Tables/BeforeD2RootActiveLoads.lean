module
public import ConvexUnfolding.Nets.Fibers.MaskDecodeFacts
public import ConvexUnfolding.Nets.Fibers.AllMaskCount

/-!
Copyright (c) 2026 Robert D. Barish. Released under Apache-2.0.

# Both active baseline edges from the owner loads of a literal mask
-/
@[expose] public section
namespace ConvexUnfolding.SectionK.RootCutGeometry
open ConvexUnfolding.SectionG.LabelGluing ConvexUnfolding.SectionG.SourcePatchDual
open ConvexUnfolding.SectionG.AllMaskCount
open ConvexUnfolding.SectionH.CountingExterior ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionI.Fib

private theorem baseline_retained (N : Nat) (m : List Bool) (c v : Nat)
    (hc : c<285) (hv : v<285) (hlit : edgeOf c v∈extEdgesLit)
    (hb : bitEdge N (extPart 2697 (extPos N) m) (edgeOf c v)=true) :
    ¬MC.Kmask N m c v := by
  rintro ⟨p,hp,hl,hm⟩
  let d := (min c v,max c v)
  have hsh : shiftPair N d=d := by
    have h1 : min c v<285 := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) hc
    have h2 : max c v<285 := Nat.max_lt.mpr ⟨hc,hv⟩
    unfold shiftPair d; simp only []; rw [sh_small h1,sh_small h2]
  have hmemE : d∈extEdges N := List.mem_map.mpr ⟨_,hlit,hsh⟩
  have hx := List.idxOf_lt_length_of_mem hmemE
  have hx' := hx
  rw [extEdges_length] at hx
  change bitEdge N (extPart 2697 (extPos N) m) d=true at hb
  unfold bitEdge at hb
  rw [hsh] at hb
  unfold extPart at hb
  rw [bit_ofFn _ _ hx] at hb
  simp only [] at hb
  have hpos : extPos N ((extEdges N).idxOf d)=p := by
    unfold extPos
    rw [MC.getD_lt _ _ hx',List.getElem_idxOf hx']
    change (fullLabels N).idxOf (min c v,max c v)=p
    rw [←hl,MC.getD_lt _ _ hp]
    exact List.Nodup.idxOf_getElem (MC.fullLabels_nodup N) p hp
  rw [hpos,hm] at hb
  exact Bool.false_ne_true hb

private theorem active_baseline_edge : edgeOf 0 78∈extEdgesLit ∧ edgeOf 1 79∈extEdgesLit := by
  decide +kernel

/-- Positive target and total weight three times the target force a positive load
at each active owner. A retained spoke is therefore forbidden at either owner. -/
theorem active_baseline_rows (N T : Nat) (m : List Bool) (ws o : List Nat)
    (hlen : ws.length=N) (hsum : ws.sum=3*T) (ht : 0<T) (hol : o.length=N)
    (hentries : ∀ i, i<N → o.getD i 0<3 ∧ o.getD i 0≠2)
    (hl0 : SATWeights.choose ws (o.map (fun v => v==0))≤T)
    (hl1 : SATWeights.choose ws (o.map (fun v => v==1))≤2*T)
    (reject : ∀ c, (c=0 ∨ c=1) → ¬MC.Kmask N m c (L43.baseOf c) →
      1≤SATWeights.choose ws (o.map (fun v => v==c)) → False) :
    let e := extPart 2697 (extPos N) m
    baselineRows.all (fun b => !(b.1==0 || b.1==1) || !bitEdge N e (edgeOf b.1 b.2))=true := by
  intro e
  have hmem := mem_of_getD hol hentries
  have hsl : (selector o).length=ws.length := by simp only [selector,List.length_map,hol,hlen]
  have hsplit := choose_split _ _ hsl
  rw [←selector_owner_one o hmem,hsum] at hsplit
  unfold selector at hsplit
  have load0 : 1≤SATWeights.choose ws (o.map (fun v => v==0)) := by omega
  have load1 : 1≤SATWeights.choose ws (o.map (fun v => v==1)) := by omega
  have bits : bitEdge N e (edgeOf 0 78)=false ∧ bitEdge N e (edgeOf 1 79)=false := by
    constructor
    · cases hb : bitEdge N e (edgeOf 0 78) with
      | false => rfl
      | true =>
        have hn := baseline_retained N m 0 78 (by decide) (by decide) active_baseline_edge.1 hb
        exact False.elim (reject 0 (Or.inl rfl) (by rwa [L43.base_vals.1]) load0)
    · cases hb : bitEdge N e (edgeOf 1 79) with
      | false => rfl
      | true =>
        have hn := baseline_retained N m 1 79 (by decide) (by decide) active_baseline_edge.2 hb
        exact False.elim (reject 1 (Or.inr rfl) (by rwa [L43.base_vals.2.1]) load1)
  rw [baselineRows_eq]
  simp [bits.1,bits.2]

#print axioms active_baseline_rows
end ConvexUnfolding.SectionK.RootCutGeometry
