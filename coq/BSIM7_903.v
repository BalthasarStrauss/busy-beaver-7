(* BSIM7_903.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 903) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=195421208463 ops=41169521 p=12 *)
Lemma bsim_903_00 : halts (TM_from_str "1RB0RG_1RC1RA_1LD1RD_0LB0LE_---1LF_1RG1LC_1LF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41169537). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42753220060082 ops=41322483 p=12 *)
Lemma bsim_903_01 : halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_1RG1RE_1LE1RF_1RA0RC_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41322499). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=176560628249135 ops=41435374 p=12 *)
Lemma bsim_903_02 : halts (TM_from_str "1RB0LC_1RC1RE_1LD1RC_1LE1LD_0RF0LG_---1LA_1RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41435390). vm_cast_no_check (eq_refl (Some true)). Qed.
