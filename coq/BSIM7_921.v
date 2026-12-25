(* BSIM7_921.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 921) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43601582986619 ops=23464495 p=12 *)
Lemma bsim_921_00 : halts (TM_from_str "1RB---_1LC0LB_1RD0LB_1RE0RC_1LC1RF_1RG0RA_0RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23464511). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=269795967736 ops=23601358 p=12 *)
Lemma bsim_921_01 : halts (TM_from_str "1RB0RC_1LC0RG_1LA0LD_1LE---_0LF0LB_0LC1LA_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23601374). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=62600406805966 ops=23863911 p=10 *)
Lemma bsim_921_02 : halts (TM_from_str "1RB0LD_1RC1LE_0RD0RF_1LA1RD_0RG0LA_0LA0RE_---1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23863927). vm_cast_no_check (eq_refl (Some true)). Qed.
