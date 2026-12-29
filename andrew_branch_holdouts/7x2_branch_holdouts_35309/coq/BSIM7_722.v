(* BSIM7_722.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 722) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902195497 ops=1507563 p=12 *)
Lemma bsim_722_00 : halts (TM_from_str "1RB1RE_1RC0RG_1LD1RC_1RC0RA_1LF1RD_0LA0LF_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902195497 ops=1507563 p=12 *)
Lemma bsim_722_01 : halts (TM_from_str "1RB1RE_1RC0RG_1LD1RC_1RC0RA_1LF1RD_0LA0LF_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902195480 ops=1507563 p=12 *)
Lemma bsim_722_02 : halts (TM_from_str "1RB1RE_1RC0RG_1LD1RC_1RC0RA_1LF1RD_0LA0LF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
