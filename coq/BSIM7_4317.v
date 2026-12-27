(* BSIM7_4317.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4317) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29704245592821 ops=25964965 p=12 *)
Lemma bsim_4317_00 : halts (TM_from_str "1RB0LC_0LA1RE_1LD0RA_1LE1LG_0RF0RE_1LF1LA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25964981). vm_cast_no_check (eq_refl (Some true)). Qed.
