module

public import ConvexUnfolding.Nets.Registered.ConstructW

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# Meaning of the registered `constructW`: `ConstructSpec`

Module `ConvexUnfolding.Nets.Registered.ConstructWSpec` (split from
`ConvexUnfolding.Nets.Registered.ConstructW` to keep the elaboration memory of each module small).

Proved: `baseBlocks_length`, the word lemmas `histPartW_spec`, `srcPartW_spec`, `srcFacetsW_spec`,
**`constructWOf_spec : ReliefWSpec reliefW H → SamplesWSpec samplesW H → ConstructSpec (constructWOf reliefW samplesW) H`**,
`constructW_spec` and `constructW_polyTime` (REG3's `reliefW`).
-/

@[expose] public section
namespace ConvexUnfolding.SectionI.Reg

open Complexity
open ConvexUnfolding.TargetRuntime.BinaryArithmetic
open ConvexUnfolding.SectionI.Interface
open ConvexUnfolding.SectionE.RegisteredPairMaps
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionF.RegisteredListFold (encodeList nthWord nthWord_spec nthWord_polyTime
  nonemptyWord nonemptyWord_spec nonemptyWord_polyTime encodeList_length)
open ConvexUnfolding.SectionF.SupportingPlaneProgram (Represents)
open ConvexUnfolding.SectionC.CircuitProgram (Instruction Node)
open ConvexUnfolding.SectionC.SourceFanGeometry (Gradient)

/-! ## Meaning -/

theorem operations_length (cs : List SectionC.HistoryPlan.Coefficients) (r : Nat → Rat) :
    ∀ (k : Nat) (rs : List SectionC.HistoryPlan.Recipe),
      (SectionC.KeyedInterpreter.operations cs r k rs).length=rs.length := by
  intro k rs
  induction rs generalizing k with
  | nil => rfl
  | cons x xs ih => simp [SectionC.KeyedInterpreter.operations,ih]

theorem baseBlocks_length : baseBlocks.length=SectionC.FixedGuardData.plan.length := by
  obtain ⟨env,henv,_,_⟩ := SectionC.MacroRawStellarConstruction.macro_execution
  obtain ⟨_,last,_,hkey,_⟩ := SectionC.FixedAssociation.fixed_keyed_association env 0 (fun _ => 0)
  obtain ⟨S1,_,hS1,_⟩ := sHistoryR_rel _ (shadowInit_rel 0 henv) hkey (histAnn_of_good _ _ (fixed_keyedGood _ henv _ _))
  obtain ⟨bs,hbs,hlen,_⟩ := sHistoryR_prog _ _ _ hS1
  have h1 : SectionC.FixedAssociation.fixedOperations 0 (fun _ => 0)=baseOps.map
      (SectionC.FaceRenaming.renameOperation (SectionC.FixedGuardConstruction.sourceShift 0)) := rfl
  have h2 := sBlocks_relab (unshift_shift 0) baseOps _ _ (relab_S0 0)
  rw [← h1,hbs] at h2
  unfold baseBlocks
  rw [← h2]
  simp only [Option.getD_some,hlen,h1,List.length_map,baseOps,operations_length]

theorem flatW_flatMap {α : Type} (F : α → List W) : ∀ l : List α,
    flatW (encodeList (l.map fun j => encodeList (F j)))=encodeList (l.flatMap F) := by
  intro l
  have := flatW_encodeLists (l.map F)
  simpa [List.map_map,Function.comp_def,List.flatMap] using this

theorem lr_flatMap {α β γ : Type} {R : β → γ → Prop} (F : α → List β) (G : α → List γ) :
    ∀ l : List α, (∀ j, j∈l → ListRel R (F j) (G j)) → ListRel R (l.flatMap F) (l.flatMap G) := by
  intro l
  induction l with
  | nil => intro _; exact ListRel.nil
  | cons a l ih =>
    intro h
    simp only [List.flatMap_cons]
    exact lr_append' (h a (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem lr_getD {α β : Type} {R : α → β → Prop} : ∀ {as : List α} {bs : List β} (j : Nat) (da : α) (db : β),
    ListRel R as bs → j<bs.length → R (as.getD j da) (bs.getD j db)
  | _,_,_,_,_,.nil,h => by simp at h
  | _,_,0,_,_,.cons h _,_ => by simpa using h
  | _,_,j+1,da,db,.cons _ t,h => by simpa using lr_getD j da db t (by simpa using h)

theorem lr_mapShift (base : Nat) : ∀ is : List Instruction,
    ListRel InstrRep (is.map fun i => shiftInstrW (pairWords (rep base) (relWord i))) (is.map (shiftI base))
  | [] => ListRel.nil
  | i::is => ListRel.cons (shiftInstrW_rep base i) (lr_mapShift base is)

theorem lr_instrWords : ∀ is : List Instruction, ListRel InstrRep (is.map instrWord) is
  | [] => ListRel.nil
  | i::is => ListRel.cons (instrWord_rep i) (lr_instrWords is)

theorem mU_spec (g : W) (gws : List W) : mU (pairWords g (encodeList gws))=rep gws.length := by
  simp only [mU,Function.comp_def,pairWith,secondWord_pair,unaryClampW_spec,countW_value,rep]
  rw [Nat.min_eq_left (encodeList_length gws)]

theorem baseUF_rep (j : Nat) : baseUF (rep j)=rep (histLen+Lb*j) := by
  simp only [baseUF,budgetW_spec,rep,List.length_replicate]; rw [Nat.mul_comm,Nat.add_comm]

theorem shifted_words (rs : List Instruction) (j : Nat) :
    mapWith shiftInstrW (pairWords (rep (histLen+Lb*j)) (encodeList (rs.map relWord)))=
      encodeList (rs.map fun i => shiftInstrW (pairWords (rep (histLen+Lb*j)) (relWord i))) := by
  simp only [mapWith_spec,List.map_map,Function.comp_def]

/-- Words of a regular block. -/
def blockWs (gl : List W) (j : Nat) : List W :=
  [cw (firstWord (gl.getD j [])),cw (secondWord (gl.getD j [])),cw (sqnW (gl.getD j [])),
   cw (firstWord (gl.getD (j+1) [])),cw (secondWord (gl.getD (j+1) [])),cw (sqnW (gl.getD (j+1) []))]++
  relReg.map fun i => shiftInstrW (pairWords (rep (histLen+Lb*j)) (relWord i))

def finWs (gl : List W) (m : Nat) : List W :=
  [cw (firstWord (gl.getD m [])),cw (secondWord (gl.getD m [])),cw (sqnW (gl.getD m []))]++
  relFin.map fun i => shiftInstrW (pairWords (rep (histLen+Lb*m)) (relWord i))

theorem rElem_spec (gl : List W) (j : Nat) :
    rElem (pairWords (encodeList gl) (rep j))=encodeList (blockWs gl j) := by
  have e1 : rep j++[true]=rep (j+1) := by simp [rep,List.replicate_succ']
  simp only [rElem,blockWs,Reg3.catF_spec,Reg3.listOf_spec,Function.comp_def,pairWith,firstWord_pair,
    secondWord_pair,constWord,nthWord_spec,e1,baseUF_rep,relRegWs,shifted_words,List.map_cons,List.map_nil,
    Reg3.encodeList_append]
  simp [rep]

theorem finW_spec (g : W) (gws : List W) :
    finW (pairWords g (encodeList gws))=encodeList (finWs (g::gws) gws.length) := by
  have e : pairWords g (encodeList gws)=encodeList (g::gws) := rfl
  simp only [finW,finWs,Reg3.catF_spec,Reg3.listOf_spec,Function.comp_def,pairWith,constWord,mU_spec,
    baseUF_rep,relFinWs,shifted_words,List.map_cons,List.map_nil,Reg3.encodeList_append]
  rw [e,nthWord_spec]
  simp [rep]

theorem srcPartW_spec (g : W) (gws : List W) :
    srcPartW (pairWords g (encodeList gws))=
      encodeList ((List.range gws.length).flatMap (blockWs (g::gws))++finWs (g::gws) gws.length) := by
  have e : pairWords g (encodeList gws)=encodeList (g::gws) := rfl
  simp only [srcPartW,Reg3.catF_spec,Function.comp_def,pairWith,mU_spec,rangeW_spec,mapWith_spec,List.map_map,
    finW_spec,Reg3.encodeList_append]
  rw [e]
  simp only [rElem_spec]
  rw [← flatW_flatMap (blockWs (g::gws)) (List.range gws.length)]

theorem srcWords_rep (g : W) (gws : List W) (G : Gradient) (Gs : List Gradient)
    (hg : Reg3.GradRep g G) (hgs : ListRel Reg3.GradRep gws Gs) :
    ListRel InstrRep ((List.range gws.length).flatMap (blockWs (g::gws))++finWs (g::gws) gws.length)
      (srcProg histLen G Gs) := by
  have hall : ListRel Reg3.GradRep (g::gws) (G::Gs) := ListRel.cons hg hgs
  have hl := lr_length hgs
  have hj : ∀ j, j≤gws.length → Reg3.GradRep ((g::gws).getD j []) (gd (G::Gs) j) := fun j hj =>
    lr_getD j [] (0,0) hall (by simp; omega)
  rw [srcProg_closed,hl]
  refine lr_append' (lr_flatMap _ _ _ fun j hm => ?_) ?_
  · have hm' : j<gws.length := by rw [hl]; simpa using hm
    have a := hj j (by omega)
    have b := hj (j+1) (by omega)
    refine lr_append' ?_ (lr_mapShift _ _)
    exact .cons (cw_rep (gradRep_fst a)) (.cons (cw_rep (gradRep_snd a)) (.cons (cw_rep (sqnW_rep a))
      (.cons (cw_rep (gradRep_fst b)) (.cons (cw_rep (gradRep_snd b)) (.cons (cw_rep (sqnW_rep b)) .nil)))))
  · have a := hj gws.length (Nat.le_refl _)
    rw [← hl]
    exact lr_append' (.cons (cw_rep (gradRep_fst a)) (.cons (cw_rep (gradRep_snd a)) (.cons (cw_rep (sqnW_rep a)) .nil)))
      (lr_mapShift _ _)

theorem histPartW_spec (reliefW : W → W) (a : W) (rws : List W) (h : reliefW a=encodeList rws)
    (hl : rws.length=baseBlocks.length) : histPartW reliefW a=encodeList (histWs rws baseBlocks) := by
  unfold histPartW
  rw [histPartOf_apply,h,mapWith_spec]
  unfold elemsH
  rw [List.map_map]
  have : ∀ k, hElem (pairWords (encodeList rws) (pairWords (rep k) (encodeList ((baseBlocks.getD k []).map instrWord))))=
      encodeList (cw (rws.getD k [])::(baseBlocks.getD k []).map instrWord) := by
    intro k
    simp only [hElem,pairWith,Function.comp_def,firstWord_pair,secondWord_pair,constWord,nthWord_spec,rep,
      List.length_replicate,cw]
    rfl
  simp only [Function.comp_def,this]
  rw [flatW_flatMap (fun k => cw (rws.getD k [])::(baseBlocks.getD k []).map instrWord)]
  unfold histWs
  rw [range_flatMap_zip (fun r (b : List Instruction) => cw r::b.map instrWord) [] [] rws baseBlocks hl]

theorem prevW_zero : prevW (rep 0)=pointWordOf r2R := by
  rw [prevW,condWord_spec,nonemptyWord_spec,ite_cond_eq_false _ _ (by simp [rep])]
  rfl

theorem prevW_succ (j : Nat) : prevW (rep (j+1))=uPointW regRes 4 5 6 (rep (histLen+Lb*j)) := by
  rw [prevW,condWord_spec,nonemptyWord_spec,ite_cond_eq_true _ _ (by simp [rep]),Function.comp_apply,Function.comp_apply,show SectionE.RegisteredWordViews.tailWord (rep (j+1))=rep j from rfl,baseUF_rep]

theorem prevW_rep (j : Nat) : PWRep (prevW (rep j)) (prevR histLen r2R j) := by
  cases j with
  | zero => rw [prevW_zero]; exact pwRep_pointWordOf _
  | succ j =>
    rw [prevW_succ]
    have e : prevR histLen r2R (j+1)=shiftT (histLen+Lb*j) regRes 4 5 6 := rfl
    rw [e]; exact uPointW_rep regRes 4 5 6 (histLen+Lb*j)

def fPairWs (j : Nat) : List W :=
  [quadFW prevW (constWord (pointWordOf r0R)) (uPointW regRes 4 5 6 ∘ baseUF) (uPointW regRes 0 1 2 ∘ baseUF) (rep j),
   quadFW (constWord (pointWordOf r1R)) prevW (uPointW regRes 4 5 6 ∘ baseUF) (uPointW regRes 3 1 2 ∘ baseUF) (rep j)]

theorem fElem_rep (j : Nat) : ListRel FWRep (fPairWs j) (facetPair histLen r0R r1R r2R j) := by
  have hp := prevW_rep j
  have q := fun (a b c : Nat) => uPointW_rep regRes a b c (histLen+Lb*j)
  simp only [fPairWs,quadFW,pairWith,Function.comp_def,baseUF_rep,constWord]
  exact .cons ⟨_,_,_,_,rfl,hp,pwRep_pointWordOf _,q 4 5 6,q 0 1 2⟩
    (.cons ⟨_,_,_,_,rfl,pwRep_pointWordOf _,hp,q 4 5 6,q 3 1 2⟩ .nil)

theorem srcFacetsW_spec (g : W) (gws : List W) :
    ∃ fws, srcFacetsW (pairWords g (encodeList gws))=encodeList fws ∧
      ListRel FWRep fws (srcRegs histLen r0R r1R r2R gws.length) := by
  have hf : ∀ j, fElem (rep j)=encodeList (fPairWs j) := by
    intro j; simp [fElem,fPairWs,Reg3.listOf_spec]
  let F := fPairWs
  refine ⟨(List.range gws.length).flatMap F++
    [quadFW (constWord (pointWordOf r0R)) (constWord (pointWordOf r1R)) prevW (uPointW finRes 0 1 2 ∘ baseUF)
      (rep gws.length)],?_,?_⟩
  · simp only [srcFacetsW,Reg3.catF_spec,Function.comp_def,pairWith,constWord,mU_spec,rangeW_spec,mapWith_spec,
      List.map_map,secondWord_pair,finFW,Reg3.listOf_spec,List.map_cons,List.map_nil,Reg3.encodeList_append,hf]
    rw [flatW_flatMap F]
  · rw [srcRegs_closed]
    refine lr_append' (lr_flatMap _ _ _ fun j _ => fElem_rep j) ?_
    have hp := prevW_rep gws.length
    simp only [quadFW,pairWith,Function.comp_def,baseUF_rep,constWord]
    exact .cons ⟨_,_,_,_,rfl,pwRep_pointWordOf _,pwRep_pointWordOf _,hp,uPointW_rep finRes 0 1 2 _⟩ .nil

theorem lr_facetWords : ∀ rs : List (R3 × R3 × R3 × R3), ListRel FWRep (rs.map facetWordOf) rs
  | [] => ListRel.nil
  | r::rs => ListRel.cons (fwRep_facetWordOf r) (lr_facetWords rs)

/-- **`ConstructSpec` for the registered construct.** -/
theorem constructWOf_spec (reliefW samplesW : W → W) (H : W → Nat) (hr : ReliefWSpec reliefW H)
    (hs : SamplesWSpec samplesW H) : ConstructSpec (constructWOf reliefW samplesW) H := by
  intro x src hx o ho
  obtain ⟨nodes,hrun,hrel⟩ := construct_fun x src hx _ _ o ho
  obtain ⟨rws,hrw,hrrel⟩ := hr x src hx
  obtain ⟨sws,hsw,hsrel⟩ := hs x src hx
  obtain ⟨g,gws,hgw,hg,hgs⟩ := Reg3.gradW_first_tail rootSW _ rootSW_rep sws _ hsrel
  generalize ha : pairWords x (List.replicate (H x) true)=a at hrw hsw ⊢
  have hgF : gradF samplesW a=pairWords g (encodeList gws) := by
    simp only [gradF,Function.comp_apply,pairWith,constWord,hsw]; exact hgw
  have hlen : rws.length=baseBlocks.length := by
    rw [lr_length hrrel,baseBlocks_length,List.length_map,List.length_range]
  obtain ⟨fws,hfws,hfrel⟩ := srcFacetsW_spec g gws
  have hgl : gws.length=(actGs x (SectionB.FiniteSchedule.compressionBits (H x))).length := lr_length hgs
  unfold constructWOf
  rw [constructWGen_apply,hgF,histPartW_spec reliefW a rws hrw hlen,srcPartW_spec,hfws,Reg3.spliceW_spec,
    ← Reg3.encodeList_append,← Reg3.encodeList_append,← List.append_assoc]
  refine ⟨nodes,circuitsRep_of ?_ hrun ?_ hrel⟩
  · exact lr_append' (lr_append' (lr_instrWords _) (histWs_rep _ hrrel)) (srcWords_rep g gws _ _ hg hgs)
  · rw [← hgl]
    unfold fullRegs fixedFWs
    exact listRel_splice (lr_facetWords fixedRegs) hfrel

/-- With REG3's unconditional `reliefW`. -/
theorem constructW_spec (samplesW : W → W) (H : W → Nat) (hs : SamplesWSpec samplesW H) :
    ConstructSpec (constructWOf Reg3.reliefW samplesW) H :=
  constructWOf_spec _ _ H (Reg3.reliefW_spec H) hs

theorem constructW_polyTime (samplesW : W → W) (hs : PolyTime samplesW) :
    PolyTime (constructWOf Reg3.reliefW samplesW) :=
  constructWOf_polyTime _ _ Reg3.reliefW_polyTime hs

end ConvexUnfolding.SectionI.Reg
