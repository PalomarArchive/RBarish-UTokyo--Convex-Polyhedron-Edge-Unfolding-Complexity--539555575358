module

public import ConvexUnfolding.Nets.Assembly.RankTable
public import ConvexUnfolding.Nets.Assembly.ReductionPrograms

/-!
Copyright (c) 2026 Robert D. Barish.
Released under Apache-2.0.

# The registered assembly program `asmW`, and the registered X2 without parameters

Proved here, with no hypothesis:

* `asmData_closed`: for `N ≥ 1`, the assembly data is the `N`-free local data
  (`asmLocal`, `localPairs`, each part sorted by the `N`-free key `cOf`) with every fixed face
  `i` replaced by its rank `rk N i = cOf i + kOf i * (N - 1)` (module `ConvexUnfolding.Nets.Assembly.RankTable`);
* `asmW`, `asmW_polyTime` and **`asmW_spec : ∀ x e, asmW (pairWords x e) = asmWordOf (asmData (srcN x) e)`**
  for **every** word `x` (valid or not):
  - `N = srcN x` is read in unary from the `sourceTag`/`triplesW` (`Nw_spec`,
    `N = 0` on malformed words);
  - for `N = 0` a depth-2697 decision tree (`dtree`) emits `asmWordOf (asmData 0 e)` directly;
  - for `N ≥ 1` a depth-2697 decision tree emits the `N`-free template (`tmplOf`: the two parts
    as sorted lists of `(cOf i, kOf i)` and the hinge pairs), and a registered map (`cmapW`
    with context `ctr N`) replaces each `(c, k)` by `ctr (c + k (N - 1))` (`instCK_spec`; `k ≤ 2`);
* `x2W := x2WOf asmW` with `x2W_polyTime` and `x2W_meaning` (the hypothesis `h2` of
  `extWOfP_meaning`), and `extWOf_x2_meaning`: Interface `extWOf_meaning` with only X1
  (`x1`, `x1W`) left as a parameter.

As for `decW`, the decision trees are of constant (astronomical) size; nothing is evaluated by
the kernel.
-/

@[expose] public section

namespace ConvexUnfolding.SectionI.Ext

open Complexity
open ConvexUnfolding.TargetRuntime BinaryArithmetic
open ConvexUnfolding.SectionE
open ConvexUnfolding.SectionE.RegisteredPairMaps ConvexUnfolding.SectionE.RegisteredWordViews
open ConvexUnfolding.SectionF.RegisteredSelection
open ConvexUnfolding.SectionF.RegisteredListFold
open ConvexUnfolding.SectionF.RegisteredIteration
open ConvexUnfolding.SectionG.EdgeRecords (ctr ctr_length)
open ConvexUnfolding.SectionG.MeshRecords (cmapW cmapW_spec cmapW_polyTime)
open ConvexUnfolding.SectionG.SourcePatchDual (bit)
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMeshData
open ConvexUnfolding.SectionH.CountingExterior.ExteriorMesh
open ConvexUnfolding.SectionH.CountingExterior.ExteriorDecode
open ConvexUnfolding.SectionH.Reduction.SourceShape (catW catW_spec catW_polyTime sourceTag sourceTag_spec
  sourceTag_polyTime triplesW triplesW_length triplesW_polyTime)
open ConvexUnfolding.SectionH.Reduction.Programs (consFalse consFalse_spec consFalse_polyTime)
open ConvexUnfolding.SectionI.ExteriorTest.UnionFind
open ConvexUnfolding.SectionI.ExteriorTest.ViewExtract (pairCtr)
open ConvexUnfolding.SectionI.Interface (W srcN srcN_of_parse)

/-! ### Only the first 2697 bits of the mask matter -/

theorem bit_take (e : List Bool) (x : Nat) (hx : x<2697) : bit (e.take 2697) x=bit e x := by
  show (e.take 2697).getD x false=e.getD x false
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]; simp [hx]

theorem filter_bit_take (e : List Bool) :
    (List.range 2697).filter (fun x => bit (e.take 2697) x)=(List.range 2697).filter (fun x => bit e x) :=
  List.filter_congr (fun x hx => bit_take e x (List.mem_range.mp hx))

theorem localPairs_take (e : List Bool) : localPairs (e.take 2697)=localPairs e := by
  unfold localPairs; rw [filter_bit_take]

theorem asmLocal_take (e : List Bool) : asmLocal (e.take 2697)=asmLocal e := by
  unfold asmLocal; rw [localPairs_take]

theorem retainedPairs_take (N : Nat) (e : List Bool) : retainedPairs N (e.take 2697)=retainedPairs N e := by
  unfold retainedPairs; rw [filter_bit_take]

theorem asmData_take (N : Nat) (e : List Bool) : asmData N (e.take 2697)=asmData N e := by
  unfold asmData; rw [retainedPairs_take]

/-! ### The closed form of the assembly data -/

/-- The actual index of fixed face `i` in the body with `N ≥ 1` sources. -/
def rk (N i : Nat) : Nat := cOf i+kOf i*(N-1)

/-- The `N`-free sort key of the fixed faces. -/
def le1 (a b : Nat) : Bool := decide (cOf a≤cOf b)

theorem rank_rk (N i : Nat) (hN : 1≤N) (hi : i<1800) : actIdx N (phiN N i)=rk N i := rank_closed N i hN hi

theorem asmLocal_some (e : List Bool) (parts : List (List Nat)) (h : asmLocal e=some parts) :
    ufTreeParts 1800 (List.range 1800) (localPairs e)=some parts ∧ parts.length=2 := by
  unfold asmLocal at h
  split at h
  · cases h
  · next ps hps =>
    split at h
    · next hc =>
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hps, hc.1.1.1⟩
    · cases h

theorem ufTreeParts_mem (n : Nat) (Vl : List Nat) (es : List (Nat × Nat)) (parts : List (List Nat))
    (h : ufTreeParts n Vl es=some parts) (part : List Nat) (hp : part∈parts) (i : Nat) (hi : i∈part) : i∈Vl := by
  unfold ufTreeParts at h
  obtain ⟨rep, _, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold ufGroups at hp
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp hp
  exact (List.mem_filter.mp hi).1

/-- **`asmData` in closed form** (every `N ≥ 1`). -/
theorem asmData_closed (N : Nat) (hN : 1≤N) (e : List Bool) :
    asmData N e=(asmLocal e).map (fun parts => parts.map (fun part =>
      ((part.mergeSort le1).map (rk N), (localPairs e).map (fun q => (rk N q.1, rk N q.2))))) := by
  rw [asmData_local N hN e]
  cases h : asmLocal e with
  | none => rfl
  | some parts =>
    simp only [Option.map_some]
    have hmem := ufTreeParts_mem _ _ _ _ (asmLocal_some e parts h).1
    apply congrArg some
    apply List.map_congr_left
    intro part hp
    have hlt : ∀ i, i∈part → i<1800 := fun i hi => List.mem_range.mp (hmem part hp i hi)
    have h1 : (part.map (fun i => actIdx N (phiN N i))).mergeSort (fun a b => decide (a≤b))=
        (part.mergeSort le1).map (rk N) := by
      rw [← List.map_mergeSort (r := le1) (s := fun a b => decide (a≤b)) (f := fun i => actIdx N (phiN N i))
        (fun a ha b hb => (rank_le_indep N a b hN (hlt a ha) (hlt b hb)).symm)]
      exact List.map_congr_left (fun i hi => rank_rk N i hN (hlt i (List.mem_mergeSort.mp hi)))
    have h2 : (localPairs e).map (fun q => (actIdx N (phiN N q.1), actIdx N (phiN N q.2)))=
        (localPairs e).map (fun q => (rk N q.1, rk N q.2)) :=
      List.map_congr_left (fun q hq => by
        rw [rank_rk N q.1 hN (localPairs_lt e q hq).1, rank_rk N q.2 hN (localPairs_lt e q hq).2])
    rw [h1, h2]

/-! ### The template emitted by the decision tree -/

def encCK (i : Nat) : Word := pairWords (ctr (cOf i)) (ctr (kOf i))
def encQ (q : Nat × Nat) : Word := pairWords (encCK q.1) (encCK q.2)

/-- `N`-free template: flag, the two parts as sorted `(c, k)` lists, the hinge pairs. -/
def tmplOf (u : Word) : Word :=
  match asmLocal u with
  | some [p0, p1] => pairWords [true] (pairWords (encodeList ((p0.mergeSort le1).map encCK))
      (pairWords (encodeList ((p1.mergeSort le1).map encCK)) (encodeList ((localPairs u).map encQ))))
  | _ => pairWords [false] []

theorem tmplOf_take (e : List Bool) : tmplOf (e.take 2697)=tmplOf e := by
  unfold tmplOf; rw [asmLocal_take, localPairs_take]

/-! ### Registered instantiation `(c, k) ↦ ctr (c + k (N - 1))` -/

/-- `ctr (N-1)` from `pairWords (ctr N) _`. -/
def nm1 (w : Word) : Word := tailWord (firstWord w)
def rep1 : Word → Word := condWord (fun w => nonemptyW (secondWord (secondWord w))) nm1 (constWord [])
def rep2 : Word → Word := condWord (fun w => nonemptyW (tailWord (secondWord (secondWord w)))) nm1 (constWord [])
/-- On `pairWords (ctr N) (pairWords (ctr c) (ctr k))`. -/
def instCK : Word → Word := catW (fun w => firstWord (secondWord w)) (catW rep1 rep2)
def bndCK : Word → Word := catW secondWord (catW firstWord firstWord)
/-- On `pairWords (ctr N) (encQ q)`. -/
def instQ : Word → Word := pairWith (fun w => instCK (pairWords (firstWord w) (firstWord (secondWord w))))
  (fun w => instCK (pairWords (firstWord w) (secondWord (secondWord w))))
def bndQ : Word → Word :=
  catW secondWord (catW (catW firstWord firstWord) (catW (catW firstWord firstWord) (catW firstWord firstWord)))

theorem nm1_polyTime : PolyTime nm1 := polyTime_comp (g:=tailWord) tailWord_polyTime firstWord_polyTime
theorem rep1_polyTime : PolyTime rep1 :=
  condWord_polyTime _ _ _ (polyTime_comp (g:=nonemptyW) nonemptyW_polyTime
    (polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime)) nm1_polyTime (constWord_polyTime _)
theorem rep2_polyTime : PolyTime rep2 :=
  condWord_polyTime _ _ _ (polyTime_comp (g:=nonemptyW) nonemptyW_polyTime
    (polyTime_comp (g:=tailWord) tailWord_polyTime (polyTime_comp (g:=secondWord) secondWord_polyTime
      secondWord_polyTime))) nm1_polyTime (constWord_polyTime _)
theorem instCK_polyTime : PolyTime instCK :=
  catW_polyTime _ _ (polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime)
    (catW_polyTime _ _ rep1_polyTime rep2_polyTime)
theorem bndCK_polyTime : PolyTime bndCK :=
  catW_polyTime _ _ secondWord_polyTime (catW_polyTime _ _ firstWord_polyTime firstWord_polyTime)
theorem instQ_polyTime : PolyTime instQ :=
  pairWith_polyTime _ _
    (polyTime_comp (g:=instCK) instCK_polyTime (pairWith_polyTime _ _ firstWord_polyTime
      (polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime)))
    (polyTime_comp (g:=instCK) instCK_polyTime (pairWith_polyTime _ _ firstWord_polyTime
      (polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime)))
theorem bndQ_polyTime : PolyTime bndQ := by
  have f2 := catW_polyTime _ _ firstWord_polyTime firstWord_polyTime
  exact catW_polyTime _ _ secondWord_polyTime (catW_polyTime _ _ f2 (catW_polyTime _ _ f2 f2))

theorem bndCK_length (c x : Word) : (bndCK (pairWords c x)).length=2*c.length+x.length := by
  simp only [bndCK, catW_spec, firstWord_pair, secondWord_pair, List.length_append]; omega

theorem bndQ_length (c x : Word) : (bndQ (pairWords c x)).length=6*c.length+x.length := by
  simp only [bndQ, catW_spec, firstWord_pair, secondWord_pair, List.length_append]; omega

theorem ctr_tail (n : Nat) : (ctr n).tail=ctr (n-1) := by simp [ctr, List.tail_replicate]

theorem instCK_spec (N c k : Nat) (hk : k≤2) :
    instCK (pairWords (ctr N) (pairWords (ctr c) (ctr k)))=ctr (c+k*(N-1)) := by
  simp only [instCK, catW_spec, rep1, rep2, condWord_spec, nonemptyW_spec, nm1, firstWord_pair,
    secondWord_pair, tailWord, ctr_tail, constWord]
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;>
    simp [ctr, List.replicate_append_replicate] <;> omega

theorem encCK_spec (N i : Nat) : instCK (pairWords (ctr N) (encCK i))=ctr (rk N i) :=
  instCK_spec N (cOf i) (kOf i) (kOf_le i)

theorem encQ_spec (N : Nat) (q : Nat × Nat) : instQ (pairWords (ctr N) (encQ q))=pairCtr (rk N q.1, rk N q.2) := by
  simp only [instQ, pairWith, firstWord_pair, secondWord_pair, encQ, encCK_spec, pairCtr]

theorem rk_le (N i : Nat) : rk N i≤cOf i+2*N := by
  unfold rk
  have := Nat.mul_le_mul_right (N-1) (kOf_le i)
  omega

theorem encCK_bound (N i : Nat) :
    (instCK (pairWords (ctr N) (encCK i))).length≤(bndCK (pairWords (ctr N) (encCK i))).length := by
  rw [encCK_spec, bndCK_length, ctr_length, ctr_length]
  have := rk_le N i
  simp only [encCK, Complexity.pairWords_length, ctr_length]; omega

theorem encQ_bound (N : Nat) (q : Nat × Nat) :
    (instQ (pairWords (ctr N) (encQ q))).length≤(bndQ (pairWords (ctr N) (encQ q))).length := by
  rw [encQ_spec, bndQ_length, ctr_length]
  have h1 := rk_le N q.1
  have h2 := rk_le N q.2
  simp only [pairCtr, encQ, encCK, Complexity.pairWords_length, ctr_length]; omega

/-- Instantiation of one template list with the context. -/
def instL (g bnd sel : Word → Word) (w : Word) : Word := cmapW g bnd (pairWords (firstWord w) (sel w))

theorem instL_polyTime (g bnd sel : Word → Word) (hg : PolyTime g) (hb : PolyTime bnd) (e k : Nat)
    (hbnd : ∀ c x, (bnd (pairWords c x)).length≤e*c.length+k*x.length+0) (hs : PolyTime sel) :
    PolyTime (instL g bnd sel) :=
  polyTime_comp (g:=cmapW g bnd) (cmapW_polyTime g bnd hg hb e k 0 hbnd) (pairWith_polyTime _ _ firstWord_polyTime hs)

def tA0 (w : Word) : Word := firstWord (secondWord (secondWord w))
def tA1 (w : Word) : Word := firstWord (secondWord (secondWord (secondWord w)))
def tR (w : Word) : Word := secondWord (secondWord (secondWord (secondWord w)))

/-- Instantiation of the whole template, on `pairWords (ctr N) template`. -/
def instAll : Word → Word :=
  condWord (fun w => firstWord (secondWord w))
    (pairWith (constWord [true]) (pairWith (pairWith (instL instCK bndCK tA0) (instL instQ bndQ tR))
      (pairWith (pairWith (instL instCK bndCK tA1) (instL instQ bndQ tR)) (constWord []))))
    (constWord (pairWords [false] []))

theorem instAll_polyTime : PolyTime instAll := by
  have s2 : PolyTime (fun w => secondWord (secondWord w)) :=
    polyTime_comp (g:=secondWord) secondWord_polyTime secondWord_polyTime
  have s3 : PolyTime (fun w => secondWord (secondWord (secondWord w))) :=
    polyTime_comp (g:=secondWord) secondWord_polyTime s2
  have hA0 : PolyTime tA0 := polyTime_comp (g:=firstWord) firstWord_polyTime s2
  have hA1 : PolyTime tA1 := polyTime_comp (g:=firstWord) firstWord_polyTime s3
  have hR : PolyTime tR := polyTime_comp (g:=secondWord) secondWord_polyTime s3
  have bCK : ∀ c x, (bndCK (pairWords c x)).length≤2*c.length+1*x.length+0 := by
    intro c x; rw [bndCK_length]; omega
  have bQ : ∀ c x, (bndQ (pairWords c x)).length≤6*c.length+1*x.length+0 := by
    intro c x; rw [bndQ_length]; omega
  have iA0 := instL_polyTime instCK bndCK tA0 instCK_polyTime bndCK_polyTime 2 1 bCK hA0
  have iA1 := instL_polyTime instCK bndCK tA1 instCK_polyTime bndCK_polyTime 2 1 bCK hA1
  have iR := instL_polyTime instQ bndQ tR instQ_polyTime bndQ_polyTime 6 1 bQ hR
  exact condWord_polyTime _ _ _ (polyTime_comp (g:=firstWord) firstWord_polyTime secondWord_polyTime)
    (pairWith_polyTime _ _ (constWord_polyTime _) (pairWith_polyTime _ _ (pairWith_polyTime _ _ iA0 iR)
      (pairWith_polyTime _ _ (pairWith_polyTime _ _ iA1 iR) (constWord_polyTime _))))
    (constWord_polyTime _)

theorem instL_CK (N : Nat) (sel : Word → Word) (w : Word) (l : List Nat) (hw : firstWord w=ctr N)
    (hs : sel w=encodeList (l.map encCK)) : instL instCK bndCK sel w=encodeList ((l.map (rk N)).map ctr) := by
  unfold instL
  rw [hw, hs, cmapW_spec _ _ _ _ (fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact encCK_bound N i)]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  exact encCK_spec N i

theorem instL_Q (N : Nat) (sel : Word → Word) (w : Word) (l : List (Nat × Nat)) (hw : firstWord w=ctr N)
    (hs : sel w=encodeList (l.map encQ)) :
    instL instQ bndQ sel w=encodeList ((l.map (fun q => (rk N q.1, rk N q.2))).map pairCtr) := by
  unfold instL
  rw [hw, hs, cmapW_spec _ _ _ _ (fun x hx => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; exact encQ_bound N q)]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro q _
  exact encQ_spec N q

/-- **The template instantiated at `N ≥ 1` is the encoded assembly data.** -/
theorem instAll_spec (N : Nat) (hN : 1≤N) (e : List Bool) :
    instAll (pairWords (ctr N) (tmplOf e))=asmWordOf (asmData N e) := by
  rw [asmData_closed N hN e]
  unfold tmplOf
  cases h : asmLocal e with
  | none =>
    simp only [instAll, condWord_spec, firstWord_pair, secondWord_pair, List.headD_cons, constWord,
      Option.map_none, asmWordOf, Bool.false_eq_true, ite_false]
  | some parts =>
    have hl := (asmLocal_some e parts h).2
    match parts, hl with
    | [p0, p1], _ =>
      simp only [Option.map_some, List.map_cons, List.map_nil, asmWordOf, encodeList, encD]
      simp only [instAll, condWord_spec, firstWord_pair, secondWord_pair, List.headD_cons, ite_true,
        pairWith, constWord]
      have hw : ∀ t, firstWord (pairWords (ctr N) t)=ctr N := fun t => firstWord_pair _ _
      rw [instL_CK N tA0 _ (p0.mergeSort le1) (hw _) (by simp only [tA0, secondWord_pair, firstWord_pair]),
        instL_CK N tA1 _ (p1.mergeSort le1) (hw _) (by simp only [tA1, secondWord_pair, firstWord_pair]),
        instL_Q N tR _ (localPairs e) (hw _) (by simp only [tR, secondWord_pair])]

/-! ### The source number `N` in unary -/

/-- `ctr (srcN x)` on every word (`0` on malformed words). -/
def nU : Word → Word := condWord sourceTag (catW triplesW (catW triplesW triplesW)) (constWord [])
def Nw (x : Word) : Word := iterateWord consFalse (pairWith (constWord []) nU x)

theorem nU_length (x : Word) : (nU x).length=srcN x := by
  simp only [nU, condWord_spec, sourceTag_spec, List.headD_cons]
  cases hp : BinarySource.parse x with
  | none => simp [constWord, ConvexUnfolding.SectionI.Interface.srcN, hp]
  | some src =>
    simp only [Option.isSome_some, ite_true, catW_spec, List.length_append,
      triplesW_length x src hp, srcN_of_parse hp]
    omega

theorem iter_consFalse : ∀ (k : Nat) (a : Word), iter consFalse k a=List.replicate k false++a
  | 0, a => rfl
  | k+1, a => by
    rw [iter_succ, consFalse_spec, iter_consFalse k, List.replicate_succ']; simp

theorem Nw_spec (x : Word) : Nw x=ctr (srcN x) := by
  simp only [Nw, pairWith, constWord, iterateWord_pair, iter_consFalse, nU_length, List.append_nil, ctr]

theorem nU_polyTime : PolyTime nU :=
  condWord_polyTime _ _ _ sourceTag_polyTime
    (catW_polyTime _ _ triplesW_polyTime (catW_polyTime _ _ triplesW_polyTime triplesW_polyTime))
    (constWord_polyTime _)

theorem Nw_polyTime : PolyTime Nw :=
  polyTime_comp (g:=iterateWord consFalse)
    (iterateWord_polyTime_of_additive consFalse consFalse_polyTime 1 (fun a => by rw [consFalse_spec]; simp))
    (pairWith_polyTime _ _ (constWord_polyTime _) nU_polyTime)

/-! ### The registered assembly program -/

/-- **Registered `asmData`**, on `pairWords x e`. -/
def asmW : Word → Word :=
  condWord (fun w => nonemptyW (Nw (firstWord w)))
    (fun w => instAll (pairWords (Nw (firstWord w)) (dtree 2697 tmplOf (secondWord w))))
    (fun w => dtree 2697 (fun u => asmWordOf (asmData 0 u)) (secondWord w))

theorem asmW_polyTime : PolyTime asmW := by
  have hN : PolyTime (fun w => Nw (firstWord w)) := polyTime_comp (g:=Nw) Nw_polyTime firstWord_polyTime
  exact condWord_polyTime _ _ _ (polyTime_comp (g:=nonemptyW) nonemptyW_polyTime hN)
    (polyTime_comp (g:=instAll) instAll_polyTime (pairWith_polyTime _ _ hN
      (polyTime_comp (g:=dtree 2697 tmplOf) (dtree_polyTime _ _) secondWord_polyTime)))
    (polyTime_comp (g:=dtree 2697 _) (dtree_polyTime _ _) secondWord_polyTime)

/-- **`asmW` computes the assembly data, on every input.** -/
theorem asmW_spec (x e : W) : asmW (pairWords x e)=asmWordOf (asmData (srcN x) e) := by
  simp only [asmW, condWord_spec, firstWord_pair, secondWord_pair, Nw_spec, nonemptyW_spec, dtree_spec]
  cases hN : srcN x with
  | zero => simp [ctr, asmData_take]
  | succ M =>
    have : (ctr (M+1)).isEmpty=false := by simp [ctr]
    simp only [this, Bool.not_false, ite_true]
    rw [tmplOf_take]
    exact instAll_spec (M+1) (by omega) e

/-! ### The registered X2 and exterior acceptance with only X1 as a parameter -/

/-- **Registered X2**, on `pairWords x (pairWords bits e)`. -/
def x2W : Word → Word := x2WOf asmW

theorem x2W_polyTime : PolyTime x2W := x2WOf_polyTime asmW asmW_polyTime

theorem x2W_meaning (x bits e : W) :
    (x2W (pairWords x (pairWords bits e))).headD false=
      (match BinaryTarget.parseMesh bits with | some m => x2 m (srcN x) e | none => false) :=
  x2WOf_meaning asmW asmW_spec x bits e

theorem extWOf_x2_polyTime (x1W bodyW : W → W) (h1 : PolyTime x1W) (hb : PolyTime bodyW) :
    PolyTime (extWOfP x1W x2W bodyW) :=
  extWOfP_polyTime x1W x2W bodyW h1 x2W_polyTime hb

/-- Interface `extWOf_meaning` with the registered X2: only X1 (`x1`, `x1W`) remains a parameter. -/
theorem extWOf_x2_meaning (x1 : W → W → Bool) (x1W bodyW : W → W)
    (h1 : ∀ x e, (x1W (pairWords x e)).headD false=x1 x e) :
    ∀ x src e, BinarySource.parse x=some src →
      ConvexUnfolding.SectionH.Reduction.Geometry.extAccOf (extWOfP x1W x2W bodyW) x e=
        (decode (srcN x) e && accP x1 bodyW x e) :=
  extWOf_asm_meaning x1 x1W asmW bodyW h1 asmW_spec

end ConvexUnfolding.SectionI.Ext
