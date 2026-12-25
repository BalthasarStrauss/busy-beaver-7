(* BSIM7_476.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 476) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118013381614487 ops=46580531 p=12 *)
Lemma bsim_476_00 : halts (TM_from_str "1RB---_0RC1RE_0LD0RG_1LB0RF_1RD1LF_1RA0LF_1RB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46580547). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=66009295342011 ops=47990986 p=12 *)
Lemma bsim_476_01 : halts (TM_from_str "1RB0RB_1LC1LB_0RD0LB_---1RE_1RF1RG_0LF1RA_0RD0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47991002). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=511182886208607 ops=52504658 p=12 *)
Lemma bsim_476_02 : halts (TM_from_str "1RB---_0RC0RG_1LD1RD_1LD1RE_1RB1LF_1RA0LF_0LA1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 52504674). vm_cast_no_check (eq_refl (Some true)). Qed.
