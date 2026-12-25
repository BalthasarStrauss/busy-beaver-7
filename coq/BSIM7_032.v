(* BSIM7_032.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 32) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114523600931893 ops=35023785 p=12 *)
Lemma bsim_032_00 : halts (TM_from_str "1RB0RD_1RC0LF_0LA0RC_1LE1LD_1LB0LG_0LE1LF_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35023801). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=76405552668111 ops=35486292 p=10 *)
Lemma bsim_032_01 : halts (TM_from_str "1RB---_1RC1LF_0RD1RB_1RE0RB_1LF1RA_0LG0LF_1RA1RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35486308). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=150140372063 ops=36275607 p=12 *)
Lemma bsim_032_02 : halts (TM_from_str "1RB---_1RC0RC_1RD1LE_1RE1LD_0LC0LF_0LG0RA_0LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36275623). vm_cast_no_check (eq_refl (Some true)). Qed.
