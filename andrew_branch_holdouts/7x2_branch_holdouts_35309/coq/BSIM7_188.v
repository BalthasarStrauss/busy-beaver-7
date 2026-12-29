(* BSIM7_188.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 188) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12387059914 ops=485863 p=12 *)
Lemma bsim_188_00 : halts (TM_from_str "1RB---_0RC0LA_1RD1RB_0RE0LE_1LF1RC_1LG0LF_1RD0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485879). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387059914 ops=485863 p=12 *)
Lemma bsim_188_01 : halts (TM_from_str "1RB---_0RC1LA_1RD1RB_0RE0LE_1LF1RC_1LG0LF_1RD0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 485879). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10818359568 ops=487027 p=8 *)
Lemma bsim_188_02 : halts (TM_from_str "1RB0LG_0LC1RC_0LF1RD_1RE0RD_0RB---_1LA1LF_0RD0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487043). vm_cast_no_check (eq_refl (Some true)). Qed.
