module

public import ConvexUnfolding.Nets.PropW.Relabel
public import ConvexUnfolding.Nets.Registered.BudgetSpecs
public import ConvexUnfolding.Nets.Registered.CoreAssembly4
public import ConvexUnfolding.Nets.Exterior.X2Program

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered X1 program `x1WOf constructW vertW budE`

Helpers in
`ConvexUnfolding.SectionI.X1W`; interface names in `ConvexUnfolding.SectionI.Ext`.

Pipeline on `pairWords x e`:
1. `a = pairWords x 1^(coeffHeight x)` (HGT's `heightUW`), `cw = constructW a` (REG, parameter);
2. register values at `u = 0`: REG4's budgeted SSA evaluator `regsW` with squeeze word `0` and
   budget word `budE a` (parameter);
3. vertex register triples `vertW (pairWords nPad cw)` (REG2's `VertexWSpec'`, parameter;
   `nPad` = binary `N` padded with `12·|x|` zeros);
4. the environment: for each local label `v < 901` the three coordinates of the vertex with label
   `sh N v` (`2703` rational words);
5. `x1Stage`: for the first `2697` bits `u` of `e`, the registered evaluation of the fixed Boolean
   expression `x1E PV HV nuE OE 0 u` (`ConvexUnfolding.Nets.PropW.Symbolic`) on the environment.

**Proved.**
* `Ext.x1WOf_polyTime`: `PolyTime constructW → PolyTime vertW → PolyTime budE → PolyTime (x1WOf …)`
  (all input words).
* `Ext.x1WOf_meaning`: under `Reg.ConstructSpec constructW Ext.coeffHeight`,
  `Reg.VertexWSpec' vertW` and the size-fit condition `X1RefFit constructW budE` (every register
  value at `u = 0` of the actual circuit word has `ratSize ≤ |budE a|`; it is the first half of
  REG's `EvalFitC`), for every valid `x` and every `e`:
  `(x1WOf constructW vertW budE (pairWords x e)).headD false = Ext.x1 Ext.coeffHeight x e`.
* `Ext.extWOf_x1_meaning`: EXT's `extWOf_asm_meaning` with this `x1W` (h1 needed on valid words only).

Nothing about the geometric meaning of X1 is claimed. The program follows expression trees without
sharing; its polynomial bound has astronomically large constants (see `ConvexUnfolding.Nets.PropW.Expr`).
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.X1W

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList)
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents)
open ConvexUnfolding.SectionF.SignedRationalField (total totalOf totalOf_spec totalOf_polyTime total_value)
open ConvexUnfolding.SectionI.Interface (W srcN)
open ConvexUnfolding.SectionI.Ext
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionC.CircuitProgram (Node)

/-! ### X1 reads only the first 2697 bits of the mask -/

theorem bit_take (S : List Bool) {k x : Nat} (h : x<k) :
    ConvexUnfolding.SectionG.SourcePatchDual.bit (S.take k) x=ConvexUnfolding.SectionG.SourcePatchDual.bit S x := by
  simp [ConvexUnfolding.SectionG.SourcePatchDual.bit,List.getD_eq_getElem?_getD,h]

theorem selEdges_take (N : Nat) (e : List Bool) (V : Nat → Bool) : selEdges N (e.take 2697) V=selEdges N e V := by
  unfold selEdges
  apply filterMap_congr'
  intro x hx
  rw [bit_take e (List.mem_range.mp hx)]

theorem lowerParts_take (N : Nat) (e : List Bool) : lowerParts N (e.take 2697)=lowerParts N e := by
  unfold lowerParts; rw [selEdges_take]

theorem structOK_take (N : Nat) (e : List Bool) : structOK N (e.take 2697)=structOK N e := by
  unfold structOK; rw [selEdges_take]

theorem inBR_take (N : Nat) (e : List Bool) : inBR N (e.take 2697)=inBR N e := by
  funext q; unfold inBR; rw [selEdges_take]

theorem filter_congr_mem {α : Type} (p q : α → Bool) : ∀ l : List α, (∀ a, a∈l → p a=q a) → l.filter p=l.filter q
  | [], _ => rfl
  | a::l, h => by
    rw [List.filter_cons,List.filter_cons,h a (by simp),filter_congr_mem p q l (fun b hb => h b (by simp [hb]))]

theorem selectedHinges_take (N : Nat) (e : List Bool) (L : LayoutState) :
    selectedHinges N (e.take 2697) L=selectedHinges N e L := by
  unfold selectedHinges
  rw [lowerParts_take,filter_congr_mem (fun x => ConvexUnfolding.SectionG.SourcePatchDual.bit (e.take 2697) x && !isPortB (E0 x))
    (fun x => ConvexUnfolding.SectionG.SourcePatchDual.bit e x && !isPortB (E0 x)) _ (fun x hx => by
      show (ConvexUnfolding.SectionG.SourcePatchDual.bit (e.take 2697) x && !isPortB (E0 x))=
        (ConvexUnfolding.SectionG.SourcePatchDual.bit e x && !isPortB (E0 x))
      rw [bit_take e (List.mem_range.mp hx)])]

theorem layoutOf_take (P : Nat → Q2) (N : Nat) (e : List Bool) : layoutOf P N (e.take 2697)=layoutOf P N e := by
  unfold layoutOf; rw [lowerParts_take]

theorem x1Of_take (P : Nat → Q2) (Hh : Nat → Rat) (nu : Rat) (O : Q2) (N : Nat) (e : List Bool) :
    x1Of P Hh nu O N (e.take 2697)=x1Of P Hh nu O N e := by
  rw [x1Of_core,x1Of_core,layoutOf_take,selectedHinges_take,structOK_take,inBR_take]

/-! ### Stage 2: one fixed Boolean expression per 2697-bit prefix -/

def PV (v : Nat) : Q2E := (.var (3*v), .var (3*v+1))
def HV (v : Nat) : Ex := .var (3*v+2)
def nuE : Ex := .const nuC
def OE : Q2E := (.const circumC.1, .const circumC.2)

def x1Stage : W → W := dtreeF 2697 (fun u => bexW (x1E PV HV nuE OE 0 u))

theorem x1Stage_polyTime : PolyTime x1Stage := dtreeF_polyTime _ _ (fun _ => bexW_polyTime _)

def envP (env : List Rat) (v : Nat) : Q2 := (env.getD (3*v) 0, env.getD (3*v+1) 0)
def envH (env : List Rat) (v : Nat) : Rat := env.getD (3*v+2) 0

theorem x1Stage_spec (e : W) {ws : List W} {env : List Rat} (h : EnvRep ws env) :
    x1Stage (pairWords e (encodeList ws))=[x1Of (envP env) (envH env) nuC circumC 0 e] := by
  rw [x1Stage,dtreeF_spec,bexW_eval h,x1E_eval,x1Of_take]
  rfl

/-! ### Stage 1: reference coordinates at `u = 0` -/

def mkListW : List (W → W) → W → W
  | [] => constWord []
  | f::fs => pairWith f (mkListW fs)

theorem mkListW_spec : ∀ (fs : List (W → W)) (w : W), mkListW fs w=encodeList (fs.map (fun f => f w))
  | [], _ => rfl
  | f::fs, w => by
    show pairWords (f w) (mkListW fs w)=_
    rw [mkListW_spec fs w]; rfl

theorem mkListW_polyTime : ∀ fs : List (W → W), (∀ f, f∈fs → PolyTime f) → PolyTime (mkListW fs)
  | [], _ => constWord_polyTime _
  | f::fs, h => pairWith_polyTime _ _ (h f (by simp)) (mkListW_polyTime fs (fun g hg => h g (by simp [hg])))

/-- Binary index of the vertex with label `sh N v`, from a context whose last component is binary `N`. -/
def idxW (v : Nat) : W → W :=
  if v<285 then constWord (Reg.natBits v) else totalOf (constWord (Reg.natBits v)) (fun c => secondWord (secondWord c))

def ptW (v : Nat) (c : W) : W := Reg4.lookW (pairWords (firstWord (secondWord c)) (idxW v c))

def projW : Nat → W → W
  | 0 => firstWord
  | 1 => fun w => firstWord (secondWord w)
  | _ => fun w => secondWord (secondWord w)

def coordW (k v : Nat) (c : W) : W := Reg4.lookW (pairWords (firstWord c) (projW k (ptW v c)))

def envFns : List (W → W) := (List.range 2703).map (fun i => coordW (i%3) (i/3))

theorem idxW_polyTime (v : Nat) : PolyTime (idxW v) := by
  unfold idxW
  split
  · exact constWord_polyTime _
  · exact totalOf_polyTime _ _ (constWord_polyTime _)
      (polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime)

theorem ptW_polyTime (v : Nat) : PolyTime (ptW v) :=
  polyTime_comp (g:=Reg4.lookW) Reg4.lookW_polyTime (pairWith_polyTime _ _
    (polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime) (idxW_polyTime v))

theorem projW_polyTime : ∀ k, PolyTime (projW k)
  | 0 => firstWord_polyTime
  | 1 => polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime
  | _+2 => polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime

theorem coordW_polyTime (k v : Nat) : PolyTime (coordW k v) :=
  polyTime_comp (g:=Reg4.lookW) Reg4.lookW_polyTime (pairWith_polyTime _ _ firstWord_polyTime
    (polyTime_comp (g:=projW k) (projW_polyTime k) (ptW_polyTime v)))

theorem envFns_polyTime : PolyTime (mkListW envFns) := by
  apply mkListW_polyTime
  intro f hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
  exact coordW_polyTime _ _

section Pipeline
variable (constructW vertW budE : W → W)

/-- Core input `pairWords x 1^(coeffHeight x)`. -/
def aW : W → W := pairWith (fun x => x) heightUW
def cwW (x : W) : W := constructW (aW x)
/-- Binary `N`, padded with `12·|x|` high zeros. -/
def nPadW : W → W := fun x => appendWord (pairWith Reg.srcNW (fun x => Reg.shiftW (fun _ => false) (Reg.budgetW 12 0 x)) x)
def regsInW : W → W := pairWith (fun x => budE (aW x)) (pairWith (cwW constructW) (constWord (pairWords zw [])))
def ctxW : W → W :=
  pairWith (fun x => Reg4.regsW (regsInW constructW budE x))
    (pairWith (fun x => vertW (pairWith nPadW (cwW constructW) x)) nPadW)
def refEnvW (x : W) : W := mkListW envFns (ctxW constructW vertW budE x)

/-- **The registered X1**, on `pairWords x e`. -/
def x1WOf : W → W := fun w => x1Stage (pairWords (secondWord w) (refEnvW constructW vertW budE (firstWord w)))

theorem nPadW_polyTime : PolyTime nPadW :=
  polyTime_comp (g:=appendWord) appendWord_polyTime (pairWith_polyTime _ _ Reg.srcNW_polyTime
    (polyTime_comp (g:=Reg.shiftW (fun _ => false)) (Reg.shiftW_polyTime _) (Reg.budgetW_polyTime 12 0)))

theorem aW_polyTime : PolyTime aW := pairWith_polyTime _ _ polyTime_id heightUW_polyTime

theorem x1WOf_polyTime' (hc : PolyTime constructW) (hv : PolyTime vertW) (hb : PolyTime budE) :
    PolyTime (x1WOf constructW vertW budE) := by
  have hcw : PolyTime (cwW constructW) := polyTime_comp (g:=constructW) hc aW_polyTime
  have hri : PolyTime (regsInW constructW budE) := pairWith_polyTime _ _ (polyTime_comp (g:=budE) hb aW_polyTime)
    (pairWith_polyTime _ _ hcw (constWord_polyTime _))
  have hctx : PolyTime (ctxW constructW vertW budE) := pairWith_polyTime _ _
    (polyTime_comp (g:=Reg4.regsW) Reg4.regsW_polyTime hri)
    (pairWith_polyTime _ _ (polyTime_comp (g:=vertW) hv (pairWith_polyTime _ _ nPadW_polyTime hcw)) nPadW_polyTime)
  have hre : PolyTime (refEnvW constructW vertW budE) := by
    unfold refEnvW; exact polyTime_comp (g:=mkListW envFns) envFns_polyTime hctx
  exact polyTime_comp (g:=x1Stage) x1Stage_polyTime (pairWith_polyTime _ _ secondWord_polyTime
    (polyTime_comp (g:=refEnvW constructW vertW budE) hre firstWord_polyTime))

end Pipeline

/-! ### Meaning -/

theorem totalJet_value : ∀ e : SectionC.DividedDifference.Expr,
    (SectionC.ExprSafety.totalJet e).value=SectionC.PointwiseEvaluation.value 0 e
  | .const _ => rfl
  | .param => rfl
  | .neg e => by
    show -(SectionC.ExprSafety.totalJet e).value=_
    rw [totalJet_value e]; rfl
  | .add e f => by
    show (SectionC.ExprSafety.totalJet e).value+(SectionC.ExprSafety.totalJet f).value=_
    rw [totalJet_value e,totalJet_value f]; rfl
  | .mul e f => by
    show (SectionC.ExprSafety.totalJet e).value*(SectionC.ExprSafety.totalJet f).value=_
    rw [totalJet_value e,totalJet_value f]; rfl
  | .inv e => by
    show 1/(SectionC.ExprSafety.totalJet e).value=_
    rw [totalJet_value e]; rfl

theorem readFaces_findSome_none (st : SectionC.KeyedInterpreter.State) (v : Nat) (hv : st.points v=none) :
    ∀ (qs : List SectionC.HistoryPlan.Labels) (fs : List SectionC.LiteralStellarBirth.EFacet),
      SectionC.KeyedInterpreter.readFaces st qs=some fs →
      (qs.zip fs).findSome? (fun p => Con.cornerOf v p.1 p.2)=none
  | [], _, _ => rfl
  | q::qs, fs, h => by
    simp only [SectionC.KeyedInterpreter.readFaces,SectionC.KeyedInterpreter.readFacet,
      Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨f,⟨p0,h0,p1,h1,p2,h2,n,_,rfl⟩,fs',hfs,rfl⟩ := h
    rw [List.zip_cons_cons,List.findSome?_cons]
    have hc : Con.cornerOf v q ⟨p0,p1,p2,n⟩=none := by
      unfold Con.cornerOf
      have e0 : q.1≠v := fun e => by rw [e,hv] at h0; simp at h0
      have e1 : q.2.1≠v := fun e => by rw [e,hv] at h1; simp at h1
      have e2 : q.2.2≠v := fun e => by rw [e,hv] at h2; simp at h2
      simp [e0,e1,e2]
    rw [hc]
    exact readFaces_findSome_none st v hv qs fs' hfs

def coordR (k : Nat) (p : ConvexUnfolding.RationalArea.Q3) : Rat :=
  if k=0 then p.x else if k=1 then p.y else p.z

/-- The size-fit condition of the `u = 0` evaluation (first half of REG's `EvalFitC`). -/
def X1RefFit (constructW budE : W → W) : Prop :=
  ∀ x src, BinarySource.parse x=some src → ∀ o, Con.reference coeffHeight x=some o → ∀ nodes : List Node,
    Reg.CircuitsRep (constructW (pairWords x (List.replicate (coeffHeight x) true))) nodes o.facets →
    Reg.NodesFit0 (budE (pairWords x (List.replicate (coeffHeight x) true))) nodes

theorem x1RefFit_of_evalFitC (constructW budE : W → W) (h : Reg.EvalFitC constructW budE coeffHeight) :
    X1RefFit constructW budE :=
  fun x src hx o ho nodes hc => (h x src hx o ho nodes hc).1

theorem getD_range_map {α : Type} (f : Nat → α) (n i : Nat) (d : α) :
    ((List.range n).map f).getD i d=if i<n then f i else d := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases h : i<n <;> simp [h]

theorem coord_rep (o : SectionD.BinarySourceAssembly.Output) (nodes : List Node) (pws : List W) (nP : W) (N : Nat)
    (hN : value nP=N) (hlen : pws.length=901+N)
    (hpt : ∀ w (hw : w<pws.length) e, Con.vertexExpr o w=some e → Reg.PointRep nodes (pws[w]'hw) e)
    (hsome : ∀ w, w<901+N → ∃ e, Con.vertexExpr o w=some e)
    (k v : Nat) (hk : k<3) (hv : v<901) :
    Represents (coordW k v (pairWords (encodeList (nodes.map (Reg4.valOf 0))) (pairWords (encodeList pws) nP)))
      (coordR k (Con.refPoint o (sh N v))) := by
  have hidx : value (idxW v (pairWords (encodeList (nodes.map (Reg4.valOf 0))) (pairWords (encodeList pws) nP)))=sh N v := by
    unfold idxW
    by_cases h : v<285
    · rw [ite_eq_left h]; simp only [constWord]; rw [Reg.natBits_value,sh_small N h]
    · rw [ite_eq_right h,totalOf_spec,total_value]
      simp only [constWord,secondWord_pair]
      rw [Reg.natBits_value,hN]
      simp only [sh,ConvexUnfolding.SectionC.FixedGuardConstruction.sourceShift,ite_eq_right h]
  have hsw : sh N v<pws.length := by rw [hlen]; exact (sh_base N).mpr hv
  obtain ⟨e,he⟩ := hsome (sh N v) (by rw [← hlen]; exact hsw)
  obtain ⟨ix,iy,iz,hpw,hx,hy,hz⟩ := hpt (sh N v) hsw e he
  have hptW : ptW v (pairWords (encodeList (nodes.map (Reg4.valOf 0))) (pairWords (encodeList pws) nP))=
      pairWords ix (pairWords iy iz) := by
    unfold ptW
    simp only [firstWord_pair,secondWord_pair]
    rw [Reg4.lookW_spec pws _ (pws[sh N v]'hsw) (by rw [hidx]; exact List.getElem?_eq_getElem hsw),hpw]
  have hE3 : Con.vertexE3 o (sh N v)=e := by unfold Con.vertexE3; rw [he]; rfl
  have look : ∀ (iw : W) (ex : SectionC.DividedDifference.Expr), Reg.IdxRep nodes iw ex →
      Represents (Reg4.lookW (pairWords (encodeList (nodes.map (Reg4.valOf 0))) iw))
        (SectionC.PointwiseEvaluation.value 0 ex) := by
    intro iw ex ⟨n,hn,hne⟩
    rw [Reg4.lookW_spec _ iw (Reg4.valOf 0 n) (by rw [List.getElem?_map,hn]; rfl)]
    unfold Reg4.valOf; rw [hne]; exact Reg.ratWord_represents _
  unfold coordW
  simp only [firstWord_pair]
  rw [hptW]
  rcases (by omega : k=0 ∨ k=1 ∨ k=2) with rfl|rfl|rfl
  · have := look ix e.x hx
    simp only [projW,firstWord_pair]
    unfold coordR Con.refPoint; rw [hE3]; simp only [totalJet_value]; exact this
  · have := look iy e.y hy
    simp only [projW,firstWord_pair,secondWord_pair]
    unfold coordR Con.refPoint; rw [hE3]; simp only [totalJet_value]; exact this
  · have := look iz e.z hz
    simp only [projW,secondWord_pair]
    unfold coordR Con.refPoint; rw [hE3]; simp only [totalJet_value]; exact this

theorem x1WOf_meaning' (constructW vertW budE : W → W) (hc : Reg.ConstructSpec constructW coeffHeight)
    (hv : Reg.VertexWSpec' vertW) (hf : X1RefFit constructW budE)
    (x : W) (src : BinarySource.Source) (hx : BinarySource.parse x=some src) (e : W) :
    (x1WOf constructW vertW budE (pairWords x e)).headD false=x1 coeffHeight x e := by
  obtain ⟨o,ho,_,hn,_,_,_,hread,_,_,_,_,hdom,hstore,_⟩ :=
    Con.construct_spec x src hx (SectionB.FiniteSchedule.compressionBits (coeffHeight x))
      (1/SectionC.DyadicBounds.power (SectionB.FiniteSchedule.reliefExponent (coeffHeight x)))
  have hro : Con.reference coeffHeight x=some o := ho
  obtain ⟨nodes,hcr⟩ := hc x src hx o hro
  have haW : aW x=pairWords x (List.replicate (coeffHeight x) true) := by
    simp only [aW,pairWith,heightUW_eq]
  have hnP : value (nPadW x)=Con.nOf o := by
    simp only [nPadW,pairWith,appendWord_pair,Reg.shiftW_spec,Reg.budgetW_spec,List.map_replicate,
      List.reverse_replicate]
    rw [Reg.value_append_false,Reg.srcNW_value hx,hn]
  have hnPl : value (nPadW x)≤(nPadW x).length+901 := by
    rw [hnP,hn]
    have h12 := Reg.srcN_le hx
    simp only [nPadW,pairWith,appendWord_pair,Reg.shiftW_spec,Reg.budgetW_spec,List.map_replicate,
      List.reverse_replicate,List.length_append,List.length_replicate]
    omega
  obtain ⟨pws,hpws,hplen,hpt⟩ := hv o (nPadW x) (constructW (pairWords x (List.replicate (coeffHeight x) true)))
    nodes hnP hnPl hcr
  have hfit := hf x src hx o hro nodes hcr
  have hregs : Reg4.regsW (regsInW constructW budE x)=encodeList (nodes.map (Reg4.valOf 0)) := by
    have hfit' : Reg.NodesFit (budE (pairWords x (List.replicate (coeffHeight x) true))) nodes (0*0) := by
      rw [Rat.mul_zero]; exact hfit
    have := Reg4.regsW_spec (budE (pairWords x (List.replicate (coeffHeight x) true)))
      (constructW (pairWords x (List.replicate (coeffHeight x) true))) zw [] nodes o.facets 0 hcr zw_rep
      (Reg4.fit_of_nodesFit hfit')
    rw [Rat.mul_zero] at this
    simp only [regsInW,pairWith,cwW,haW,constWord]
    exact this
  have hctx : ctxW constructW vertW budE x=
      pairWords (encodeList (nodes.map (Reg4.valOf 0))) (pairWords (encodeList pws) (nPadW x)) := by
    simp only [ctxW,pairWith]
    rw [hregs]
    simp only [cwW,haW]
    rw [hpws]
  have hsome : ∀ w, w<901+Con.nOf o → ∃ e, Con.vertexExpr o w=some e := by
    intro w hw
    rw [hstore w hw]
    cases h : (Con.pointStore o (SectionB.FiniteSchedule.compressionBits (coeffHeight x))).points w with
    | none => exact absurd ((hdom w).mp h) (fun hh => hh hw)
    | some p => exact ⟨p,rfl⟩
  have hzero : ∀ w, ¬ w<901+Con.nOf o → Con.refPoint o w=⟨0,0,0⟩ := by
    intro w hw
    have hpn := (hdom w).mpr hw
    have hve : Con.vertexExpr o w=none := readFaces_findSome_none _ w hpn _ _ hread
    unfold Con.refPoint Con.vertexE3
    rw [hve]; rfl
  have henv : EnvRep ((List.range 2703).map (fun i => coordW (i%3) (i/3)
      (pairWords (encodeList (nodes.map (Reg4.valOf 0))) (pairWords (encodeList pws) (nPadW x)))))
      ((List.range 2703).map (fun i => coordR (i%3) (Con.refPoint o (sh (Con.nOf o) (i/3))))) := by
    intro i
    rw [getD_range_map,getD_range_map]
    by_cases hi : i<2703
    · rw [ite_eq_left hi,ite_eq_left hi]
      exact coord_rep o nodes pws (nPadW x) (Con.nOf o) hnP hplen hpt hsome (i%3) (i/3) (Nat.mod_lt _ (by decide))
        (by omega)
    · rw [ite_eq_right hi,ite_eq_right hi]; exact zw_rep
  have hws : refEnvW constructW vertW budE x=encodeList ((List.range 2703).map (fun i => coordW (i%3) (i/3)
      (pairWords (encodeList (nodes.map (Reg4.valOf 0))) (pairWords (encodeList pws) (nPadW x))))) := by
    unfold refEnvW
    rw [hctx,mkListW_spec,envFns,List.map_map]
    rfl
  unfold x1WOf
  simp only [firstWord_pair,secondWord_pair]
  rw [hws,x1Stage_spec e henv]
  unfold x1
  rw [hro]
  simp only [List.headD_cons]
  rw [x1Of_relabel _ _ _ _ (srcN x),← hn]
  have hP : envP ((List.range 2703).map (fun i => coordR (i%3) (Con.refPoint o (sh (Con.nOf o) (i/3)))))=
      fun v => ((Con.refPoint o (sh (Con.nOf o) v)).x, (Con.refPoint o (sh (Con.nOf o) v)).y) := by
    funext v
    unfold envP
    rw [getD_range_map,getD_range_map]
    by_cases h : v<901
    · rw [ite_eq_left (by omega),ite_eq_left (by omega)]
      have e0 : (3*v)%3=0 := by omega
      have e1 : (3*v)/3=v := by omega
      have e2 : (3*v+1)%3=1 := by omega
      have e3 : (3*v+1)/3=v := by omega
      rw [e0,e1,e2,e3]; rfl
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),hzero _ (fun h' => h ((sh_base _).mp h'))]
  have hH : envH ((List.range 2703).map (fun i => coordR (i%3) (Con.refPoint o (sh (Con.nOf o) (i/3)))))=
      fun v => (Con.refPoint o (sh (Con.nOf o) v)).z := by
    funext v
    unfold envH
    rw [getD_range_map]
    by_cases h : v<901
    · rw [ite_eq_left (by omega)]
      have e0 : (3*v+2)%3=2 := by omega
      have e1 : (3*v+2)/3=v := by omega
      rw [e0,e1]; rfl
    · rw [ite_eq_right (by omega),hzero _ (fun h' => h ((sh_base _).mp h'))]
  rw [hP,hH]

end ConvexUnfolding.SectionI.X1W

namespace ConvexUnfolding.SectionI.Ext

open Complexity
open ConvexUnfolding.SectionI.Interface (W srcN srcN_of_parse)

/-- **Registered X1** (interface `x1W`), parametric in REG's `constructW`, REG2's `vertW` and the
budget program `budE` of the `u = 0` evaluation. -/
def x1WOf (constructW vertW budE : W → W) : W → W := X1W.x1WOf constructW vertW budE

theorem x1WOf_polyTime (constructW vertW budE : W → W) (hc : PolyTime constructW) (hv : PolyTime vertW)
    (hb : PolyTime budE) : PolyTime (x1WOf constructW vertW budE) :=
  X1W.x1WOf_polyTime' constructW vertW budE hc hv hb

/-- **Meaning of the registered X1** on every valid word. -/
theorem x1WOf_meaning (constructW vertW budE : W → W) (hc : Reg.ConstructSpec constructW coeffHeight)
    (hv : Reg.VertexWSpec' vertW) (hf : X1W.X1RefFit constructW budE) :
    ∀ x src, BinarySource.parse x=some src → ∀ e,
      (x1WOf constructW vertW budE (pairWords x e)).headD false=x1 coeffHeight x e :=
  fun x src hx e => X1W.x1WOf_meaning' constructW vertW budE hc hv hf x src hx e

/-- EXT's `extWOf_meaning` with the registered X1 (its `h1` is needed on valid words only). -/
theorem extWOf_x1_meaning (constructW vertW budE asmW bodyW : W → W)
    (hc : Reg.ConstructSpec constructW coeffHeight) (hv : Reg.VertexWSpec' vertW) (hf : X1W.X1RefFit constructW budE)
    (hasm : ∀ x e, asmW (pairWords x e)=asmWordOf (asmData (srcN x) e)) :
    ∀ x src e, BinarySource.parse x=some src →
      ConvexUnfolding.SectionH.Reduction.Geometry.extAccOf
        (extWOfP (x1WOf constructW vertW budE) (x2WOf asmW) bodyW) x e=
        (ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode.decode (srcN x) e &&
          accP (x1 coeffHeight) bodyW x e) := by
  intro x src e hp
  have hN : 1≤srcN x := by
    rw [srcN_of_parse hp]; exact ConvexUnfolding.SectionH.CountingExterior.ExteriorCount.nSrc_pos x src hp
  rw [extAccOf_extWOfP,decode_indep _ hN,x1WOf_meaning constructW vertW budE hc hv hf x src hp e,
    x2WOf_meaning asmW hasm]
  simp only [accP,Bool.and_assoc]
  try rfl

theorem extWOf_x1_polyTime (constructW vertW budE asmW bodyW : W → W) (hc : PolyTime constructW)
    (hv : PolyTime vertW) (hb : PolyTime budE) (ha : PolyTime asmW) (hbody : PolyTime bodyW) :
    PolyTime (extWOfP (x1WOf constructW vertW budE) (x2WOf asmW) bodyW) :=
  extWOf_asm_polyTime _ asmW bodyW (x1WOf_polyTime constructW vertW budE hc hv hb) ha hbody

end ConvexUnfolding.SectionI.Ext
