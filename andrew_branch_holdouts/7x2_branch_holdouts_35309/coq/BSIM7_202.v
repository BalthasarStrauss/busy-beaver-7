(* BSIM7_202.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 202) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10819938237 ops=487070 p=8 *)
Lemma bsim_202_00 : halts (TM_from_str "1RB0RA_0RC---_0LD1RD_0LE1RA_1LF1LE_1RC0LG_1RG0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487086). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11721473736 ops=487070 p=8 *)
Lemma bsim_202_01 : halts (TM_from_str "1RB0RA_0RC1RA_0LD1RB_0LE---_1LF1LE_1RC0LG_0LC0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487086). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11721473737 ops=487070 p=8 *)
Lemma bsim_202_02 : halts (TM_from_str "1RB0RA_0RC1RA_0LD1RB_0LE---_1LF1LE_1RC0LG_0LF0LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487086). vm_cast_no_check (eq_refl (Some true)). Qed.
