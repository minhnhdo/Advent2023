inductive Expr : Type where
| Const : Nat → Expr
| Plus  : Expr → Expr → Expr
| Times : Expr → Expr → Expr

def eval : Expr → Nat
| .Const n => n
| .Plus  e1 e2 => eval e1 + eval e2
| .Times e1 e2 => eval e1 * eval e2

inductive Instr : Type where
| Push : Nat → Instr
| Add  : Instr
| Mult : Instr

def instr_semantics : Instr → (List Nat → List Nat)
| .Push n, s => n :: s
| .Add,  y :: x :: s => (x + y) :: s
| .Mult, y :: x :: s => (x * y) :: s
| _, _ => []

def execute : List Instr → List Nat → List Nat
| [],        s => s
| (i :: is), s => execute is (instr_semantics i s)

def compile : Expr → List Instr
| .Const x => [ .Push x ]
| .Plus  e1 e2 => compile e1 ++ compile e2 ++ [ .Add  ]
| .Times e1 e2 => compile e1 ++ compile e2 ++ [ .Mult ]

theorem execute_compile_append : execute (a ++ b) s = execute b (execute a s) :=
  by
    induction a generalizing s with
    | nil =>
      simp [execute]
    | cons a _ ih =>
      cases a <;> cases s <;> simp [execute, instr_semantics, ih]

theorem compile_correct' : execute (compile e) s = eval e :: s :=
  by
    induction e generalizing s with
    | Const => simp [execute, compile, eval, instr_semantics]
    | Plus e₁ e₂ ih₁ ih₂ =>
      simp [compile, eval]
      repeat rw [execute_compile_append]
      have ih := ih₂ (s := execute (compile e₁) s)
      rw (occs := [2]) [ih₁] at ih
      rw [ih]
      simp [execute, instr_semantics]
    | Times e₁ e₂ ih₁ ih₂ =>
      simp [compile, eval]
      repeat rw [execute_compile_append]
      have ih := ih₂ (s := execute (compile e₁) s)
      rw (occs := [2]) [ih₁] at ih
      rw [ih]
      simp [execute, instr_semantics]

theorem compile_correct : execute (compile e) [] = [ eval e ] :=
  compile_correct'
