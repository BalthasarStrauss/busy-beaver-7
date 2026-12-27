(* BSIM7_2773.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2773) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18326064151256 ops=33787690 p=12 *)
Lemma bsim_2773_00 : halts (TM_from_str "1RB0RA_1LC1LE_1RD0LB_0RE0RC_0LA1LF_0LG---_0LE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33787706). vm_cast_no_check (eq_refl (Some true)). Qed.
