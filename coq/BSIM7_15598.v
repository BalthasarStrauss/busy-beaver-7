(* BSIM7_15598.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15598) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40613511555540 ops=26761696 p=12 *)
Lemma bsim_15598_00 : halts (TM_from_str "1RB0LG_1RC0LE_0LD0RC_0RB1LE_1LA1LF_1LB1LE_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26761712). vm_cast_no_check (eq_refl (Some true)). Qed.
