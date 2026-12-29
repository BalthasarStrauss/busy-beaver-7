(* BSIM7_207.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 207) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11721703932 ops=487072 p=8 *)
Lemma bsim_207_00 : halts (TM_from_str "1RB0RA_0RC---_0LC1RD_0LE1RA_1LF1LE_1RC0LG_1RD0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487088). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10819938270 ops=487072 p=8 *)
Lemma bsim_207_01 : halts (TM_from_str "1RB0RA_0RC---_0LD1RD_0LE1RA_1LF1LE_1RC0LG_1LB0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487088). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10819938266 ops=487072 p=8 *)
Lemma bsim_207_02 : halts (TM_from_str "1RB0RA_0RC---_0LD1RD_0LE1RA_1LF1LE_1RC0LG_1LE0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487088). vm_cast_no_check (eq_refl (Some true)). Qed.
