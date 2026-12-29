(* BSIM7_239.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 239) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13580330568 ops=500363 p=12 *)
Lemma bsim_239_00 : halts (TM_from_str "1RB---_1RC0LA_1RD1LG_1LE0RD_0RF0LF_1LC1RD_0LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 500379). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20369937384 ops=500363 p=12 *)
Lemma bsim_239_01 : halts (TM_from_str "1RB---_1RC0LA_1RD1LG_1LE0RD_0RF0LF_1LC1RD_1RE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 500379). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=13580171006 ops=500363 p=12 *)
Lemma bsim_239_02 : halts (TM_from_str "1RB---_1RC1LE_0RD0RC_1LE1LB_0LF0LG_1LB0RD_1RB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 500379). vm_cast_no_check (eq_refl (Some true)). Qed.
