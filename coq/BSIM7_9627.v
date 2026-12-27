(* BSIM7_9627.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9627) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55438759950638 ops=25637539 p=12 *)
Lemma bsim_9627_00 : halts (TM_from_str "1RB1LE_1RC0LF_0LD0RC_0RB1RE_1LB1LG_0LA1LB_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25637555). vm_cast_no_check (eq_refl (Some true)). Qed.
