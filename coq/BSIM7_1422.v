(* BSIM7_1422.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1422) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88457491958045 ops=22636676 p=10 *)
Lemma bsim_1422_00 : halts (TM_from_str "1RB1RC_0LA0LE_1LD---_1RE0LC_1LF0RD_0LB0RG_0RD1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22636692). vm_cast_no_check (eq_refl (Some true)). Qed.
