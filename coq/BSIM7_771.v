(* BSIM7_771.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 771) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84799041095 ops=40360561 p=12 *)
Lemma bsim_771_00 : halts (TM_from_str "1RB0LG_0RC1RC_1LD1RB_0LE0LF_1LF0RC_0RG0LA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40360577). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=14050304003347 ops=40410714 p=12 *)
Lemma bsim_771_01 : halts (TM_from_str "1RB0RF_1LC0RA_1LA1LD_1RC0LE_1LB0LG_0RD0RC_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40410730). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=271417464655730 ops=40428165 p=12 *)
Lemma bsim_771_02 : halts (TM_from_str "1RB0LC_1LB1RC_1RF0RD_1RE0LA_1LA1RA_0LG---_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40428181). vm_cast_no_check (eq_refl (Some true)). Qed.
