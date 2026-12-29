(* BSIM7_061.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 61) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11374311914 ops=327101 p=12 *)
Lemma bsim_061_00 : halts (TM_from_str "1RB1RD_1RC0RA_1LA0LB_0RF1LE_1RF0LE_0RG---_1LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 327117). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12530407669 ops=331785 p=10 *)
Lemma bsim_061_01 : halts (TM_from_str "1RB0LA_0RC1RB_1LC1RD_1RE1LA_1RC1RF_0RG0RE_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 331801). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12530407701 ops=331789 p=10 *)
Lemma bsim_061_02 : halts (TM_from_str "1RB0LA_0RC0LG_1LC1RD_1RE1LA_1RC1RF_0RG0RE_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 331805). vm_cast_no_check (eq_refl (Some true)). Qed.
