(* BSIM7_469.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 469) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28658841243 ops=854489 p=12 *)
Lemma bsim_469_00 : halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_1RF1RE_1RD0RC_0RA0LE_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 854505). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28659644244 ops=854504 p=12 *)
Lemma bsim_469_01 : halts (TM_from_str "1RB0LE_1RC1RF_0RD0LF_1RE1RG_1LA1LE_1RB0RA_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 854520). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28659644244 ops=854504 p=12 *)
Lemma bsim_469_02 : halts (TM_from_str "1RB0RF_1RC1RA_0RD0LA_1RE1RG_1LF1LE_1RB0LE_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 854520). vm_cast_no_check (eq_refl (Some true)). Qed.
