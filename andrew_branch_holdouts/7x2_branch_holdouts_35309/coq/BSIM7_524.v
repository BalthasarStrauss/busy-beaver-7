(* BSIM7_524.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 524) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12715325511 ops=1037366 p=12 *)
Lemma bsim_524_00 : halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC1RG_0LC1LF_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1037382). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12714369299 ops=1044939 p=12 *)
Lemma bsim_524_01 : halts (TM_from_str "1RB---_0LC1LB_1RE0LD_1LC1RB_0RF0LF_1RD0RG_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1044955). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12714369290 ops=1044939 p=12 *)
Lemma bsim_524_02 : halts (TM_from_str "1RB1LF_1LC0RA_0LD0RD_1LA0LE_1LB0LG_0RB1RF_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1044955). vm_cast_no_check (eq_refl (Some true)). Qed.
