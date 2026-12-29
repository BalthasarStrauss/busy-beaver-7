(* BSIM7_715.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 715) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902675979 ops=1507563 p=12 *)
Lemma bsim_715_00 : halts (TM_from_str "1RB1RC_0LC0RG_1LF1RD_1RE0RA_1LD1RE_0LA0LF_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902675960 ops=1507563 p=12 *)
Lemma bsim_715_01 : halts (TM_from_str "1RB1RC_0LC0RG_1LF1RD_1RE0RA_1LD1RE_0LA0LF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123122461075 ops=1507563 p=12 *)
Lemma bsim_715_02 : halts (TM_from_str "1RB1RD_0RC0RG_1RD0LA_1LE1RF_0LA0LE_0RC0RA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
