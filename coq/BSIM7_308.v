(* BSIM7_308.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 308) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=222702146906583 ops=69651668 p=12 *)
Lemma bsim_308_00 : halts (TM_from_str "1RB0LC_1RC1RE_0LD1RB_0LE1LD_1RA1LF_0LG0RC_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 69651684). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=230439594307001 ops=72610548 p=12 *)
Lemma bsim_308_01 : halts (TM_from_str "1RB1RD_1LC0LB_1RA0LB_0RE0LE_0RA1RF_0RA0RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 72610564). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=9701916088293 ops=74666682 p=12 *)
Lemma bsim_308_02 : halts (TM_from_str "1RB0LE_0RC0RD_0LD1LA_1RE1RG_1LF0RA_0LA1RC_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 74666698). vm_cast_no_check (eq_refl (Some true)). Qed.
