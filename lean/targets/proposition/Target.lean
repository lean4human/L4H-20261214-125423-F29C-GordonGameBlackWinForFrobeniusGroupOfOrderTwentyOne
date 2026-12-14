import Mathlib

def gordonLegal {G : Type*} [DecidableEq G] (advance : G → G → G)
    (current : G) (visited used : Finset G) (step : G) : Prop :=
  step ∉ used ∧ advance current step ∉ visited

def gordonWins {G : Type*} [DecidableEq G] (advance : G → G → G) :
    ℕ → G → Finset G → Finset G → Prop
  | 0, _, _, _ => False
  | fuel + 1, current, visited, used =>
      ∃ step, gordonLegal advance current visited used step ∧
        ¬ gordonWins advance fuel (advance current step)
          (insert (advance current step) visited) (insert step used)

def gordonFirstWins {G : Type*} [Fintype G] [DecidableEq G]
    (advance : G → G → G) (identity : G) : Prop :=
  gordonWins advance (Fintype.card G) identity {identity} ∅

def terracePositions {G : Type*} (advance : G → G → G) (identity : G)
    (steps : List G) : List G :=
  steps.scanl advance identity

def terracePlay {G : Type*} (advance : G → G → G) (identity : G)
    (steps : List G) : Prop :=
  steps.Nodup ∧ identity ∉ steps ∧ (terracePositions advance identity steps).Nodup

def f21Advance (a b : Fin 21) : Fin 21 :=
  ⟨((a.val / 7 + b.val / 7) % 3) * 7 + (a.val % 7 + 2 ^ (a.val / 7) * (b.val % 7)) % 7,
    by omega⟩

def f21Terrace : List (Fin 21) :=
  [1,2,3,5,7,4,8,6,12,17,15,9,14,13,20,11,18,10,19,16]

def wishpool_target_prop : Prop :=
  ¬ gordonFirstWins f21Advance 0 ∧
    terracePlay f21Advance 0 f21Terrace ∧ f21Terrace.length = 20 ∧
    ∀ steps, terracePlay f21Advance 0 steps → steps.length ≤ 20
