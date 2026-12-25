(* BSIM7_410.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 410) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4142814739397 ops=20089785 p=12 *)
Lemma bsim_410_00 : halts (TM_from_str "1RB0RE_1LC0RA_1LD0LB_0LE0LC_0LF0RA_1RA0LG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20089801). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=90438919859432 ops=30946242 p=12 *)
Lemma bsim_410_01 : halts (TM_from_str "1RB0RE_0RC1RA_1LD1LE_1LE1LC_0RF0LD_1RG1RB_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30946258). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=2934722446136 ops=39451527 p=12 *)
Lemma bsim_410_02 : halts (TM_from_str "1RB1RC_0RC0RG_1LD0RF_1LE1LA_1LG0LA_---1RA_0RD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39451543). vm_cast_no_check (eq_refl (Some true)). Qed.
