(* BSIM7_793.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 793) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9790433902488 ops=21631674 p=8 *)
Lemma bsim_793_00 : halts (TM_from_str "1RB1LE_0LC1RB_1RD0RC_1LA1RF_0LA0RG_0RG0RD_---0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21631690). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=67041903770 ops=21759303 p=12 *)
Lemma bsim_793_01 : halts (TM_from_str "1RB1RG_0LC0LB_1LF1LD_1RE1LB_0RC0RE_0LA1RA_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21759319). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=33410105557118 ops=21795178 p=12 *)
Lemma bsim_793_02 : halts (TM_from_str "1RB0LA_0LC1RD_1LC1LA_1RE1LF_0RB1RG_---0RB_0RC0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21795194). vm_cast_no_check (eq_refl (Some true)). Qed.
