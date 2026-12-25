(* BSIM7_722.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 722) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176982398 ops=21075990 p=12 *)
Lemma bsim_722_00 : halts (TM_from_str "1RB0RE_0RC1RA_1LC0LD_1RB1LD_1RF0RC_---0LG_0LD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=43176979382 ops=21075990 p=12 *)
Lemma bsim_722_01 : halts (TM_from_str "1RB1LD_0RC1RE_1LC0LD_1RB1LA_1RB0RF_1RG0RC_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=15749441843221 ops=21103914 p=7 *)
Lemma bsim_722_02 : halts (TM_from_str "1RB0LG_1LC1RD_1LA0RB_1RE0RC_1RF1RC_1RG---_0LC1LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21103930). vm_cast_no_check (eq_refl (Some true)). Qed.
