(* BSIM7_232.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 232) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12387821909 ops=497318 p=12 *)
Lemma bsim_232_00 : halts (TM_from_str "1RB---_0RC1LA_1RD1RB_0RE0LE_1LF1RC_1LG0LF_1RE0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 497334). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387212308 ops=498563 p=12 *)
Lemma bsim_232_01 : halts (TM_from_str "1RB---_0RC0LA_1RD1RB_0RE0LE_1LF1RC_1LG0LF_0LB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 498579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387212308 ops=498563 p=12 *)
Lemma bsim_232_02 : halts (TM_from_str "1RB---_0RC1LA_1RD1RB_0RE0LE_1LF1RC_1LG0LF_0LB0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 498579). vm_cast_no_check (eq_refl (Some true)). Qed.
