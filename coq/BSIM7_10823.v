(* BSIM7_10823.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10823) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=434711032571215 ops=45440111 p=12 *)
Lemma bsim_10823_00 : halts (TM_from_str "1RB1LA_1LC1RD_1RE0RD_0RB0LE_0LF1RC_1LA1LG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45440127). vm_cast_no_check (eq_refl (Some true)). Qed.
