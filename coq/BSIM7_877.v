(* BSIM7_877.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 877) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54240416109 ops=27247298 p=12 *)
Lemma bsim_877_00 : halts (TM_from_str "1RB1LD_0LC1LE_1RD1LB_0RE0RD_---1RF_1LG0RA_1LC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27247314). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=193513597707343 ops=27263313 p=7 *)
Lemma bsim_877_01 : halts (TM_from_str "1RB0LG_0RC0RB_1RD0LA_1RE0RA_0RF0LF_1RG---_1LA0LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 27263329). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=76710399644169 ops=27546866 p=12 *)
Lemma bsim_877_02 : halts (TM_from_str "1RB1LE_1RC1RA_1RD0RB_0LE0RE_1LF0LA_1LG0LC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27546882). vm_cast_no_check (eq_refl (Some true)). Qed.
