(* BSIM7_719.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 719) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902675960 ops=1507563 p=12 *)
Lemma bsim_719_00 : halts (TM_from_str "1RB1RE_1LC0RG_1LD1RC_1RC0RA_1LF1RD_0LA0LF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=184682090029 ops=1507563 p=12 *)
Lemma bsim_719_01 : halts (TM_from_str "1RB1RE_1RC0RC_1LD1RC_---0RA_1LF1RG_0LA0LF_1LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902195481 ops=1507563 p=12 *)
Lemma bsim_719_02 : halts (TM_from_str "1RB1RE_1RC0RC_1LD1RC_---0RA_1LF1RG_0LA0LF_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
