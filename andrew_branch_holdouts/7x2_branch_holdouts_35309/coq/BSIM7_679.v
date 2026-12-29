(* BSIM7_679.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 679) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153903316546 ops=1507562 p=12 *)
Lemma bsim_679_00 : halts (TM_from_str "1RB1RF_0LC1RC_---1RD_1RE0RA_1LD0LF_1LG1RD_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902675936 ops=1507562 p=12 *)
Lemma bsim_679_01 : halts (TM_from_str "1RB1RF_0LC1RC_---1RD_1RE0RA_1LD1RE_1LG1RD_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902996277 ops=1507563 p=12 *)
Lemma bsim_679_02 : halts (TM_from_str "1RB0LC_0RC0RG_1RD0LA_1LE1RF_1LF0LE_0RC0RA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
