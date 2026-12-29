(* BSIM7_206.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 206) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11721703934 ops=487072 p=8 *)
Lemma bsim_206_00 : halts (TM_from_str "1RB0RA_0RC---_0LC1RD_0LE1RA_1LF1LE_1RC0LG_1LB0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487088). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11721703930 ops=487072 p=8 *)
Lemma bsim_206_01 : halts (TM_from_str "1RB0RA_0RC---_0LC1RD_0LE1RA_1LF1LE_1RC0LG_1LE0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487088). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11721703934 ops=487072 p=8 *)
Lemma bsim_206_02 : halts (TM_from_str "1RB0RA_0RC---_0LC1RD_0LE1RA_1LF1LE_1RC0LG_1RC0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487088). vm_cast_no_check (eq_refl (Some true)). Qed.
