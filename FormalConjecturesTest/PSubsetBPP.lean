/-
Copyright 2026 Sentria Inc.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import FormalConjecturesForMathlib.Computability.Complexity

/-!
# `P ⊆ BPP` in the formal-conjectures model

This file proves `ComplexityTheory.P ⊆ ComplexityTheory.BPP`, for the definitions of `P` and `BPP`
in `FormalConjecturesForMathlib/Computability/Complexity.lean` of
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures), whose statement
`ComplexityTheory.P_subset_BPP` is in `FormalConjectures/Millennium/PvsNP.lean`.

For `L ∈ P`, take the polynomial `p = 0` and the relation `R (x, r) = L x`. There is exactly one
random string of length `0`, and `R` agrees with `L` on it, so the ratio is `1 ≥ 2 / 3`. It remains
to show that `R = L ∘ Prod.fst` is polynomial-time computable for the bitstring encoding of pairs.

* `fstComputer` is a three-stack TM2 machine that reads the self-delimiting first block of the
  encoding of a pair, empties the rest of the input and writes the first component on its output
  stack, in at most `2 * n + 1` steps on an input of length `n` (`fstComputableInPolyTime`).
* `TM2ComputableInPolyTime.comp_of_length_le` composes two polynomial-time TM2 machines when the
  intermediate output is no longer than the input.

The composition construction (`TM2Compose`) follows Mathlib PR #44441 by vincentqb
(https://github.com/leanprover-community/mathlib4/pull/44441, Apache-2.0), adapted to the Mathlib
revision formal-conjectures pins, with the polynomial output-length bound replaced by an explicit
length hypothesis. If that PR lands in the Mathlib that formal-conjectures uses, this file can use
`TM2ComputableInPolyTime.comp` instead.
-/

open Computability StateTransition Function

namespace PSubsetBPP

/-! ### Generic facts about runs -/

/-- Induction along a run `h` from `a` to `b`. -/
theorem EvalsTo.induction_on {σ : Type*} {f : σ → Option σ} {a b : σ} (h : EvalsTo f a (some b))
    (motive : ℕ → σ → Prop) (zero : motive 0 a)
    (succ : ∀ n c c', motive n c → f c = some c' → motive (n + 1) c') : motive h.steps b := by
  suffices ∀ n c, (flip bind f)^[n] (some a) = some c → motive n c from this _ _ h.evals_in_steps
  intro n
  induction n with
  | zero => rintro c ⟨⟩; exact zero
  | succ n ih =>
    intro c' hc'
    rw [Function.iterate_succ_apply'] at hc'
    obtain ⟨c, hc, hc'⟩ := Option.bind_eq_some_iff.1 hc'
    exact succ n c c' (ih c hc) hc'

/-- A map sending every step of `f` to a step of `g` sends a run of `f` to a run of `g` with the
same number of steps. -/
def EvalsTo.map {σ τ : Type*} {f : σ → Option σ} {g : τ → Option τ} (tr : σ → τ)
    (htr : ∀ c c', f c = some c' → g (tr c) = some (tr c')) {a b : σ} (h : EvalsTo f a (some b)) :
    EvalsTo g (tr a) (some (tr b)) where
  steps := h.steps
  evals_in_steps := EvalsTo.induction_on h (fun n c ↦ (flip bind g)^[n] (some (tr a)) = some (tr c)) rfl
    fun n c c' ih hc ↦ by rw [Function.iterate_succ_apply', ih]; exact htr c c' hc

/-- Evaluating a polynomial with natural coefficients is monotone. -/
theorem polynomial_eval_mono (p : Polynomial ℕ) {m n : ℕ} (h : m ≤ n) : p.eval m ≤ p.eval n := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => simpa using Nat.add_le_add hp₁ hp₂
  | monomial k c => simpa using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h k)

open Turing

/-- `initList` puts the input on the input stack and leaves every other stack empty. -/
theorem initList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₀)) :
    initList tm s = ⟨some tm.main, tm.initialState, update (fun _ ↦ []) tm.k₀ s⟩ := by
  simp only [initList]
  congr 1
  funext k
  by_cases h : k = tm.k₀
  · subst h; simp
  · simp [h]

/-- `haltList` puts the output on the output stack and leaves every other stack empty. -/
theorem haltList_eq (tm : FinTM2) (s : List (tm.Γ tm.k₁)) :
    haltList tm s = ⟨none, tm.initialState, update (fun _ ↦ []) tm.k₁ s⟩ := by
  simp only [haltList]
  congr 1
  funext k
  by_cases h : k = tm.k₁
  · subst h; simp
  · simp [h]

namespace TM2

variable {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}

open Turing.TM2 Turing.TM2.Stmt

/-- A transfer loop between distinct stacks `k₁` and `k₂`: the label `L` pops `k₁` into the state,
from which `rd` reads the popped letter translated by `get`; if there was none, it jumps to `L'`,
otherwise to `P x`, which pushes `x` onto `k₂` and jumps back to `L`. -/
theorem iterate_transfer (M : Λ → Stmt Γ Λ σ) {k₁ k₂ : K} (hk : k₁ ≠ k₂) {get : Γ k₁ → Γ k₂}
    {rd : σ → Option (Γ k₂)} {w : σ → Option (Γ k₁) → σ} {L L' : Λ} {P : Γ k₂ → Λ}
    (hL : M L = pop k₁ w (goto fun s ↦ (rd s).elim L' P))
    (hP : ∀ x, M (P x) = push k₂ (fun _ ↦ x) (goto fun _ ↦ L))
    (hrd : ∀ s o, rd (w s o) = o.map get) (hw : ∀ s o o', w (w s o) o' = w s o')
    (S : ∀ k, List (Γ k)) (s : σ) :
    (flip bind (step M))^[2 * (S k₁).length + 1] (some ⟨some L, s, S⟩) =
      some ⟨some L', w s none, update (update S k₁ []) k₂ (((S k₁).map get).reverse ++ S k₂)⟩ := by
  generalize hl : S k₁ = l
  induction l generalizing S s with
  | nil =>
    have hS : update S k₁ [] = S := Function.update_eq_self_iff.2 hl.symm
    simp [flip, hL, hl, hrd, hS]
  | cons x l ih =>
    have h₂ : (flip bind (step M))^[2] (some ⟨some L, s, S⟩) =
        some ⟨some L, w s (some x), update (update S k₁ l) k₂ (get x :: S k₂)⟩ := by
      simp [flip, hL, hP, hl, hrd, Function.update_of_ne hk.symm]
    rw [show 2 * (x :: l).length + 1 = 2 * l.length + 1 + 2 by rw [List.length_cons]; omega,
      Function.iterate_add_apply, h₂, ih _ _ (by simp [Function.update_of_ne hk])]
    simp [hw, Function.update_comm hk.symm]

end TM2

/-! ### Composition of TM2 machines (after Mathlib PR #44441) -/

namespace TM2Compose

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (tm₁ tm₂ : FinTM2)

/-- Stacks of the composed machine: those of both machines and one more. -/
abbrev K' : Type := tm₁.K ⊕ tm₂.K ⊕ Unit

/-- Letters of the stacks of the composed machine; the extra stack holds input letters of
`tm₂`. -/
abbrev Γ' : K' tm₁ tm₂ → Type
  | .inl k => tm₁.Γ k
  | .inr (.inl k) => tm₂.Γ k
  | .inr (.inr _) => tm₂.Γ tm₂.k₀

/-- Labels of the composed machine: those of both machines and two transfer loops. -/
abbrev Λ' : Type := tm₁.Λ ⊕ tm₂.Λ ⊕ Bool × Option (tm₂.Γ tm₂.k₀)

/-- States of the composed machine: those of both machines and a one-letter buffer. -/
abbrev σ' : Type := tm₁.σ × tm₂.σ × Option (tm₂.Γ tm₂.k₀)

variable {tm₁ tm₂}

/-- Stacks of the composed machine from stacks of both machines and the extra stack. -/
@[simp]
def combine (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k)) (t : List (tm₂.Γ tm₂.k₀)) :
    ∀ k, List (Γ' tm₁ tm₂ k)
  | .inl k => S₁ k
  | .inr (.inl k) => S₂ k
  | .inr (.inr _) => t

@[simp]
theorem update_combine_inl (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k))
    (t : List (tm₂.Γ tm₂.k₀)) (k : tm₁.K) (x : List (tm₁.Γ k)) :
    update (combine S₁ S₂ t) (.inl k) x = combine (update S₁ k x) S₂ t := by
  funext k'; rcases k' with k' | k' | _ <;> simp [Function.update_of_ne]

@[simp]
theorem update_combine_inr_inl (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k))
    (t : List (tm₂.Γ tm₂.k₀)) (k : tm₂.K) (x : List (tm₂.Γ k)) :
    update (combine S₁ S₂ t) (.inr (.inl k)) x = combine S₁ (update S₂ k x) t := by
  funext k'; rcases k' with k' | k' | _ <;> simp [Function.update_of_ne]

@[simp]
theorem update_combine_inr_inr (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k))
    (t x : List (tm₂.Γ tm₂.k₀)) :
    update (combine S₁ S₂ t) (.inr (.inr ())) x = combine S₁ S₂ x := by
  funext k'; rcases k' with k' | k' | _ <;> simp [Function.update_of_ne]

/-- A statement of `tm₁` as one of the composed machine; `halt` starts the first transfer. -/
def trStmt₁ : TM2.Stmt tm₁.Γ tm₁.Λ tm₁.σ → TM2.Stmt (Γ' tm₁ tm₂) (Λ' tm₁ tm₂) (σ' tm₁ tm₂)
  | .push k f q => .push (.inl k) (fun s ↦ f s.1) (trStmt₁ q)
  | .peek k f q => .peek (.inl k) (fun s o ↦ (f s.1 o, s.2)) (trStmt₁ q)
  | .pop k f q => .pop (.inl k) (fun s o ↦ (f s.1 o, s.2)) (trStmt₁ q)
  | .load f q => .load (fun s ↦ (f s.1, s.2)) (trStmt₁ q)
  | .branch f q₁ q₂ => .branch (fun s ↦ f s.1) (trStmt₁ q₁) (trStmt₁ q₂)
  | .goto f => .goto fun s ↦ .inl (f s.1)
  | .halt => .goto fun _ ↦ .inr (.inr (false, none))

/-- A statement of `tm₂` as one of the composed machine. -/
def trStmt₂ : TM2.Stmt tm₂.Γ tm₂.Λ tm₂.σ → TM2.Stmt (Γ' tm₁ tm₂) (Λ' tm₁ tm₂) (σ' tm₁ tm₂)
  | .push k f q => .push (.inr (.inl k)) (fun s ↦ f s.2.1) (trStmt₂ q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s o ↦ (s.1, f s.2.1 o, s.2.2)) (trStmt₂ q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s o ↦ (s.1, f s.2.1 o, s.2.2)) (trStmt₂ q)
  | .load f q => .load (fun s ↦ (s.1, f s.2.1, s.2.2)) (trStmt₂ q)
  | .branch f q₁ q₂ => .branch (fun s ↦ f s.2.1) (trStmt₂ q₁) (trStmt₂ q₂)
  | .goto f => .goto fun s ↦ .inr (.inl (f s.2.1))
  | .halt => .halt

/-- A configuration of `tm₁` as one of the composed machine. -/
def trCfg₁ (w : tm₂.σ × Option (tm₂.Γ tm₂.k₀)) (S₂ : ∀ k, List (tm₂.Γ k))
    (t : List (tm₂.Γ tm₂.k₀)) (c : TM2.Cfg tm₁.Γ tm₁.Λ tm₁.σ) :
    TM2.Cfg (Γ' tm₁ tm₂) (Λ' tm₁ tm₂) (σ' tm₁ tm₂) :=
  ⟨some (c.l.elim (.inr (.inr (false, none))) .inl), (c.var, w), combine c.stk S₂ t⟩

/-- A configuration of `tm₂` as one of the composed machine. -/
def trCfg₂ (v₁ : tm₁.σ) (r : Option (tm₂.Γ tm₂.k₀)) (S₁ : ∀ k, List (tm₁.Γ k))
    (t : List (tm₂.Γ tm₂.k₀)) (c : TM2.Cfg tm₂.Γ tm₂.Λ tm₂.σ) :
    TM2.Cfg (Γ' tm₁ tm₂) (Λ' tm₁ tm₂) (σ' tm₁ tm₂) :=
  ⟨c.l.map fun l ↦ .inr (.inl l), (v₁, c.var, r), combine S₁ c.stk t⟩

theorem stepAux_trStmt₁ (q : TM2.Stmt tm₁.Γ tm₁.Λ tm₁.σ) (v : tm₁.σ)
    (w : tm₂.σ × Option (tm₂.Γ tm₂.k₀)) (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k))
    (t : List (tm₂.Γ tm₂.k₀)) :
    TM2.stepAux (trStmt₁ q) (v, w) (combine S₁ S₂ t) = trCfg₁ w S₂ t (TM2.stepAux q v S₁) := by
  induction q generalizing v S₁ with
  | branch f q₁ q₂ ih₁ ih₂ => simp [trStmt₁, ih₁, ih₂]; cases f v <;> rfl
  | _ => simp_all [trStmt₁, trCfg₁]

theorem stepAux_trStmt₂ (q : TM2.Stmt tm₂.Γ tm₂.Λ tm₂.σ) (v₁ : tm₁.σ) (v : tm₂.σ)
    (r : Option (tm₂.Γ tm₂.k₀)) (S₁ : ∀ k, List (tm₁.Γ k)) (S₂ : ∀ k, List (tm₂.Γ k))
    (t : List (tm₂.Γ tm₂.k₀)) :
    TM2.stepAux (trStmt₂ q) (v₁, v, r) (combine S₁ S₂ t) =
      trCfg₂ v₁ r S₁ t (TM2.stepAux q v S₂) := by
  induction q generalizing v S₂ with
  | branch f q₁ q₂ ih₁ ih₂ => simp [trStmt₂, ih₁, ih₂]; cases f v <;> rfl
  | _ => simp_all [trStmt₂, trCfg₂]

variable (e : tm₁.Γ tm₁.k₁ → tm₂.Γ tm₂.k₀)

/-- The program of the composed machine. -/
def tr : Λ' tm₁ tm₂ → TM2.Stmt (Γ' tm₁ tm₂) (Λ' tm₁ tm₂) (σ' tm₁ tm₂)
  | .inl l => trStmt₁ (tm₁.m l)
  | .inr (.inl l) => trStmt₂ (tm₂.m l)
  | .inr (.inr (false, none)) =>
      .pop (.inl tm₁.k₁) (fun s o ↦ (s.1, s.2.1, o.map e))
        (.goto fun s ↦ s.2.2.elim (.inr (.inr (true, none))) fun x ↦ .inr (.inr (false, some x)))
  | .inr (.inr (false, some x)) =>
      .push (.inr (.inr ())) (fun _ ↦ x) (.goto fun _ ↦ .inr (.inr (false, none)))
  | .inr (.inr (true, none)) =>
      .pop (.inr (.inr ())) (fun s o ↦ (s.1, s.2.1, o))
        (.goto fun s ↦ s.2.2.elim (.inr (.inl tm₂.main)) fun x ↦ .inr (.inr (true, some x)))
  | .inr (.inr (true, some x)) =>
      .push (.inr (.inl tm₂.k₀)) (fun _ ↦ x) (.goto fun _ ↦ .inr (.inr (true, none)))

/-- The composed machine: it runs `tm₁`, moves its output onto the input stack of `tm₂`,
translating letters by `e`, and runs `tm₂`. -/
abbrev machine : FinTM2 where
  K := K' tm₁ tm₂
  k₀ := .inl tm₁.k₀
  k₁ := .inr (.inl tm₂.k₁)
  Γ := Γ' tm₁ tm₂
  Λ := Λ' tm₁ tm₂
  main := .inl tm₁.main
  σ := σ' tm₁ tm₂
  initialState := (tm₁.initialState, tm₂.initialState, none)
  m := tr e

theorem step_trCfg₁ (w : tm₂.σ × Option (tm₂.Γ tm₂.k₀)) (S₂ : ∀ k, List (tm₂.Γ k))
    (t : List (tm₂.Γ tm₂.k₀)) (c c' : TM2.Cfg tm₁.Γ tm₁.Λ tm₁.σ) (h : TM2.step tm₁.m c = some c') :
    (machine e).step (trCfg₁ w S₂ t c) = some (trCfg₁ w S₂ t c') := by
  obtain ⟨_ | l, v, S⟩ := c <;> cases h
  exact congrArg some (stepAux_trStmt₁ (tm₁.m l) v w S S₂ t)

theorem step_trCfg₂ (v₁ : tm₁.σ) (r : Option (tm₂.Γ tm₂.k₀)) (S₁ : ∀ k, List (tm₁.Γ k))
    (t : List (tm₂.Γ tm₂.k₀)) (c c' : TM2.Cfg tm₂.Γ tm₂.Λ tm₂.σ) (h : TM2.step tm₂.m c = some c') :
    (machine e).step (trCfg₂ v₁ r S₁ t c) = some (trCfg₂ v₁ r S₁ t c') := by
  obtain ⟨_ | l, v, S⟩ := c <;> cases h
  exact congrArg some (stepAux_trStmt₂ (tm₂.m l) v₁ v r S₁ S t)

theorem initList_machine (l : List (tm₁.Γ tm₁.k₀)) :
    initList (machine e) l = trCfg₁ (tm₂.initialState, none) (fun _ ↦ []) [] (initList tm₁ l) := by
  rw [initList_eq, initList_eq]
  simp only [trCfg₁]
  congr 1
  funext k; rcases k with k | k | _ <;> simp [Function.update_of_ne]

theorem haltList_machine (l : List (tm₂.Γ tm₂.k₁)) :
    haltList (machine e) l = trCfg₂ tm₁.initialState none (fun _ ↦ []) [] (haltList tm₂ l) := by
  rw [haltList_eq, haltList_eq]
  simp only [trCfg₂]
  congr 1
  funext k; rcases k with k | k | _ <;> simp [Function.update_of_ne]

/-- The two transfers lead from the halting configuration of `tm₁` with output `y` to the initial
configuration of `tm₂` with input `y.map e`, in `4 * y.length + 2` steps. -/
def transfers (y : List (tm₁.Γ tm₁.k₁)) :
    EvalsTo (machine e).step (trCfg₁ (tm₂.initialState, none) (fun _ ↦ []) [] (haltList tm₁ y))
      (some (trCfg₂ tm₁.initialState none (fun _ ↦ []) [] (initList tm₂ (y.map e)))) where
  steps := 4 * y.length + 2
  evals_in_steps := by
    have h₁ : (flip bind (TM2.step (tr e)))^[2 * y.length + 1]
        (some (trCfg₁ (tm₂.initialState, none) (fun _ ↦ []) [] (haltList tm₁ y))) =
        some ⟨some (.inr (.inr (true, none))), (tm₁.initialState, tm₂.initialState, none),
          combine (fun _ ↦ []) (fun _ ↦ []) (y.map e).reverse⟩ := by
      simpa [trCfg₁, haltList_eq] using TM2.iterate_transfer (tr e) (k₁ := .inl tm₁.k₁)
        (k₂ := .inr (.inr ())) (get := e) (rd := (·.2.2)) (w := fun s o ↦ (s.1, s.2.1, o.map e))
        (L := .inr (.inr (false, none))) (L' := .inr (.inr (true, none)))
        (P := fun x ↦ .inr (.inr (false, some x))) (by simp) rfl (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ _ _ ↦ rfl) (combine (update (fun _ ↦ []) tm₁.k₁ y) (fun _ ↦ []) [])
        (tm₁.initialState, tm₂.initialState, none)
    have h₂ : (flip bind (TM2.step (tr e)))^[2 * y.length + 1]
        (some ⟨some (.inr (.inr (true, none))), (tm₁.initialState, tm₂.initialState, none),
          combine (fun _ ↦ []) (fun _ ↦ []) (y.map e).reverse⟩) =
        some (trCfg₂ tm₁.initialState none (fun _ ↦ []) [] (initList tm₂ (y.map e))) := by
      simpa [trCfg₂, initList_eq] using TM2.iterate_transfer (tr e) (k₁ := .inr (.inr ()))
        (k₂ := .inr (.inl tm₂.k₀)) (get := id) (rd := (·.2.2)) (w := fun s o ↦ (s.1, s.2.1, o))
        (L := .inr (.inr (true, none))) (L' := .inr (.inl tm₂.main))
        (P := fun x ↦ .inr (.inr (true, some x))) (by simp) rfl (fun _ ↦ rfl) (fun _ _ ↦ by simp)
        (fun _ _ _ ↦ rfl) (combine (fun _ ↦ []) (fun _ ↦ []) (y.map e).reverse)
        (tm₁.initialState, tm₂.initialState, none)
    rw [show 4 * y.length + 2 = 2 * y.length + 1 + (2 * y.length + 1) by omega,
      Function.iterate_add_apply]
    exact (congrArg (flip bind (machine e).step)^[2 * y.length + 1] h₁).trans h₂

end TM2Compose

open TM2Compose in
/-- A run of `tm₂` from `y.map e` to `z` after a run of `tm₁` from `l` to `y` gives a run of the
composed machine from `l` to `z`, which takes `4 * y.length + 2` more steps. -/
def TM2Outputs.comp {tm₁ tm₂ : FinTM2} (e : tm₁.Γ tm₁.k₁ → tm₂.Γ tm₂.k₀) {l : List (tm₁.Γ tm₁.k₀)}
    {y : List (tm₁.Γ tm₁.k₁)} {l₂ : List (tm₂.Γ tm₂.k₀)} {z : List (tm₂.Γ tm₂.k₁)}
    (h₂ : TM2Outputs tm₂ l₂ (some z)) (hy : y.map e = l₂) (h₁ : TM2Outputs tm₁ l (some y)) :
    TM2Outputs (machine e) l (some z) where
  steps := h₂.steps + (4 * y.length + 2 + h₁.steps)
  evals_in_steps := by
    subst hy
    rw [initList_machine, Option.map_some _ (haltList (machine e)), haltList_machine]
    exact (((EvalsTo.map _ (step_trCfg₁ e _ _ _) h₁).trans _ _ _ _ (transfers e y)).trans _ _ _ _
      (EvalsTo.map _ (step_trCfg₂ e _ _ _ _) h₂)).evals_in_steps

/-- Composition of polynomial-time machines whose intermediate output is no longer than the
input: it runs the machine for `f`, moves the output onto the input stack of the machine for `g`,
and runs that machine. -/
noncomputable def TM2ComputableInPolyTime.comp_of_length_le {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {g : β → γ} {f : α → β}
    (hg : TM2ComputableInPolyTime eb ec g) (hf : TM2ComputableInPolyTime ea eb f)
    (hlen : ∀ a, (eb (f a)).length ≤ (ea a).length) :
    TM2ComputableInPolyTime ea ec (g ∘ f) :=
  let e : hf.tm.Γ hf.tm.k₁ → hg.tm.Γ hg.tm.k₀ := hg.inputAlphabet.symm ∘ hf.outputAlphabet
  { tm := TM2Compose.machine e
    inputAlphabet := hf.inputAlphabet
    outputAlphabet := hg.outputAlphabet
    time := hf.time + 4 * .X + 2 + hg.time
    outputsFun a :=
      { toEvalsTo := TM2Outputs.comp e (hg.outputsFun (f a)).toTM2Outputs
          (by simp [e, Function.comp_def]) (hf.outputsFun a).toTM2Outputs
        steps_le_m := by
          have hq := hlen a
          have h₁ := (hf.outputsFun a).steps_le_m
          have h₂ := (hg.outputsFun (f a)).steps_le_m.trans (polynomial_eval_mono hg.time hq)
          simp only [TM2Outputs.comp, TM2OutputsInTime.toTM2Outputs, List.length_map,
            Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
          omega } }

/-! ### A machine for the first projection -/

/-- Stacks of `fstComputer`: input, a scratch stack, output. -/
inductive FstStack
  | inp | tmp | out
  deriving DecidableEq

instance : Fintype FstStack := ⟨{FstStack.inp, FstStack.tmp, FstStack.out}, fun x ↦ by cases x <;> simp⟩

/-- Labels of `fstComputer`. `start` reads a block marker, `bit` reads a payload bit, `drain`
empties the rest of the input and `emit` moves the scratch stack onto the output stack. -/
inductive FstLabel
  | start | bit | drain | emit
  deriving DecidableEq

instance : Fintype FstLabel :=
  ⟨{FstLabel.start, FstLabel.bit, FstLabel.drain, FstLabel.emit}, fun x ↦ by cases x <;> simp⟩

open FstStack FstLabel Turing.TM2.Stmt

/-- The program of `fstComputer`; its state holds the last popped letter. -/
def fstProg : FstLabel → TM2.Stmt (fun _ : FstStack ↦ Bool) FstLabel (Option Bool)
  | start => pop inp (fun _ o ↦ o) (branch (fun s ↦ s == some true) (goto fun _ ↦ bit)
      (goto fun _ ↦ drain))
  | bit => pop inp (fun _ o ↦ o) (push tmp (fun s ↦ s.getD false) (goto fun _ ↦ start))
  | drain => pop inp (fun _ o ↦ o) (branch (fun s ↦ s.isSome) (goto fun _ ↦ drain)
      (goto fun _ ↦ emit))
  | emit => pop tmp (fun _ o ↦ o) (branch (fun s ↦ s.isSome)
      (push out (fun s ↦ s.getD false) (goto fun _ ↦ emit)) halt)

/-- A TM2 machine that maps `delimit u ++ v` to `u`, so it computes `Prod.fst` for the bitstring
encoding of pairs. -/
abbrev fstComputer : FinTM2 where
  K := FstStack
  k₀ := inp
  k₁ := out
  Γ _ := Bool
  Λ := FstLabel
  main := start
  σ := Option Bool
  initialState := none
  m := fstProg

/-- The three stacks of `fstComputer`. -/
def stks (a b c : List Bool) : FstStack → List Bool
  | inp => a
  | tmp => b
  | out => c

@[simp] theorem update_stks_inp (a b c x : List Bool) : update (stks a b c) inp x = stks x b c := by
  funext k; cases k <;> rfl

@[simp] theorem update_stks_tmp (a b c x : List Bool) : update (stks a b c) tmp x = stks a x c := by
  funext k; cases k <;> rfl

@[simp] theorem update_stks_out (a b c x : List Bool) : update (stks a b c) out x = stks a b x := by
  funext k; cases k <;> rfl

@[simp] theorem stks_inp (a b c : List Bool) : stks a b c inp = a := rfl
@[simp] theorem stks_tmp (a b c : List Bool) : stks a b c tmp = b := rfl
@[simp] theorem stks_out (a b c : List Bool) : stks a b c out = c := rfl

/-- The iterated step function of `fstProg`. -/
abbrev run (n : ℕ) : Option (TM2.Cfg (fun _ : FstStack ↦ Bool) FstLabel (Option Bool)) →
    Option (TM2.Cfg (fun _ : FstStack ↦ Bool) FstLabel (Option Bool)) :=
  (flip bind (TM2.step fstProg))^[n]

theorem run_add (m n : ℕ) (x : Option (TM2.Cfg (fun _ : FstStack ↦ Bool) FstLabel (Option Bool))) :
    run (m + n) x = run m (run n x) :=
  Function.iterate_add_apply _ _ _ _

theorem run_succ (n : ℕ) (x : Option (TM2.Cfg (fun _ : FstStack ↦ Bool) FstLabel (Option Bool))) :
    run (n + 1) x = run n (flip bind (TM2.step fstProg) x) :=
  Function.iterate_succ_apply _ _ _

open BitstringEncoding in
/-- Reading the self-delimiting block `delimit u` pushes `u` onto the scratch stack in reverse. -/
theorem run_start (u r t c : List Bool) (v : Option Bool) :
    run (2 * u.length + 1) (some ⟨some start, v, stks (delimit u ++ r) t c⟩) =
      some ⟨some drain, some false, stks r (u.reverse ++ t) c⟩ := by
  induction u generalizing t v with
  | nil => simp [run, flip, delimit, fstProg]
  | cons b u ih =>
    rw [show 2 * (b :: u).length + 1 = 2 * u.length + 1 + 2 by simp; omega, run_add]
    have h₂ : run 2 (some ⟨some start, v, stks (delimit (b :: u) ++ r) t c⟩) =
        some ⟨some start, some b, stks (delimit u ++ r) (b :: t) c⟩ := by
      show run 1 (run 1 _) = _
      simp [run, flip, delimit, fstProg]
    rw [h₂, ih]
    simp

/-- `drain` empties the input stack. -/
theorem run_drain (r t c : List Bool) (v : Option Bool) :
    run (r.length + 1) (some ⟨some drain, v, stks r t c⟩) =
      some ⟨some emit, none, stks [] t c⟩ := by
  induction r generalizing v with
  | nil => simp [run, flip, fstProg]
  | cons b r ih =>
    have h₁ : flip bind (TM2.step fstProg) (some ⟨some drain, v, stks (b :: r) t c⟩) =
        some ⟨some drain, some b, stks r t c⟩ := by
      simp [run, flip, fstProg]
    rw [List.length_cons, run_succ, h₁, ih]

/-- `emit` moves the scratch stack onto the output stack, in reverse, and halts. -/
theorem run_emit (t c : List Bool) (v : Option Bool) :
    run (t.length + 1) (some ⟨some emit, v, stks [] t c⟩) =
      some ⟨none, none, stks [] [] (t.reverse ++ c)⟩ := by
  induction t generalizing c v with
  | nil => simp [run, flip, fstProg]
  | cons b t ih =>
    have h₁ : flip bind (TM2.step fstProg) (some ⟨some emit, v, stks [] (b :: t) c⟩) =
        some ⟨some emit, some b, stks [] t (b :: c)⟩ := by
      simp [run, flip, fstProg]
    rw [List.length_cons, run_succ, h₁, ih]
    simp

open BitstringEncoding in
/-- `fstComputer` maps `delimit u ++ r` to `u` in `3 * u.length + r.length + 3` steps. -/
theorem fstComputer_run (u r : List Bool) :
    (flip bind fstComputer.step)^[3 * u.length + r.length + 3]
        (some (initList fstComputer (delimit u ++ r))) =
      some (haltList fstComputer u) := by
  have hi : initList fstComputer (delimit u ++ r) =
      (⟨some start, none, stks (delimit u ++ r) [] []⟩ :
        TM2.Cfg (fun _ : FstStack ↦ Bool) FstLabel (Option Bool)) := by
    have hs : update (fun _ : FstStack ↦ ([] : List Bool)) inp (delimit u ++ r) =
        stks (delimit u ++ r) [] [] := by
      funext k; cases k <;> first | rfl | simp [Function.update]
    exact (initList_eq fstComputer _).trans (congrArg (fun S ↦ (⟨some start, none, S⟩ :
      TM2.Cfg (fun _ : FstStack ↦ Bool) FstLabel (Option Bool))) hs)
  have hh : haltList fstComputer u =
      (⟨none, none, stks [] [] u⟩ : TM2.Cfg (fun _ : FstStack ↦ Bool) FstLabel (Option Bool)) := by
    have hs : update (fun _ : FstStack ↦ ([] : List Bool)) out u = stks [] [] u := by
      funext k; cases k <;> first | rfl | simp [Function.update]
    exact (haltList_eq fstComputer _).trans (congrArg (fun S ↦ (⟨none, none, S⟩ :
      TM2.Cfg (fun _ : FstStack ↦ Bool) FstLabel (Option Bool))) hs)
  have key : run ((u.reverse.length + 1) + ((r.length + 1) + (2 * u.length + 1)))
      (some ⟨some start, none, stks (delimit u ++ r) [] []⟩) =
        some ⟨none, none, stks [] [] u⟩ := by
    rw [run_add (u.reverse.length + 1), run_add (r.length + 1), run_start, List.append_nil,
      run_drain, run_emit, List.reverse_reverse, List.append_nil]
  rw [hi, hh, show 3 * u.length + r.length + 3 =
      u.reverse.length + 1 + (r.length + 1 + (2 * u.length + 1)) by simp; omega]
  exact key

open BitstringEncoding in
/-- `Prod.fst` is polynomial-time computable for the bitstring encoding of pairs. -/
noncomputable def fstComputableInPolyTime {α β : Type} [BitstringEncoding α] [BitstringEncoding β] :
    TM2ComputableInPolyTime (BitstringEncoding.toEncoding (α := α × β)).encode
      (BitstringEncoding.toEncoding (α := α)).encode Prod.fst where
  tm := fstComputer
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 2 * .X + 1
  outputsFun p :=
    { steps := 3 * (bitEncode p.1).length + (bitEncode p.2).length + 3
      evals_in_steps := by
        have e₁ : List.map (Equiv.refl Bool).invFun (delimit (bitEncode p.1) ++ bitEncode p.2) =
            delimit (bitEncode p.1) ++ bitEncode p.2 := List.map_id _
        have e₂ : List.map (Equiv.refl Bool).invFun (bitEncode p.1) = bitEncode p.1 :=
          List.map_id _
        exact (congrArg (fun s ↦ (flip bind fstComputer.step)^[3 * (bitEncode p.1).length +
            (bitEncode p.2).length + 3] (some (initList fstComputer s))) e₁).trans
          ((fstComputer_run (bitEncode p.1) (bitEncode p.2)).trans
            (congrArg (fun s ↦ some (haltList fstComputer s)) e₂.symm))
      steps_le_m := by
        change _ ≤ Polynomial.eval (delimit (bitEncode p.1) ++ bitEncode p.2).length _
        simp only [List.length_append, length_delimit, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
        omega }

/-! ### The theorem -/

open ComplexityTheory BitstringEncoding

/-- **P ⊆ BPP**, for the definitions of `P` and `BPP` in formal-conjectures. -/
theorem P_subset_BPP : P ⊆ BPP := by
  intro L hL
  obtain ⟨hL⟩ := hL
  refine ⟨0, L ∘ Prod.fst,
    ⟨TM2ComputableInPolyTime.comp_of_length_le hL fstComputableInPolyTime fun p ↦ ?_⟩,
    fun x ↦ ?_⟩
  · change (bitEncode p.1).length ≤ (delimit (bitEncode p.1) ++ bitEncode p.2).length
    simp only [List.length_append, length_delimit]
    omega
  · first
      | (norm_num; done)
      | (simp; done)
      | (simp; norm_num)

end PSubsetBPP
