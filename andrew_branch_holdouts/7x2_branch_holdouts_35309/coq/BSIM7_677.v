(* BSIM7_677.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 677) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902195458 ops=1507562 p=12 *)
Lemma bsim_677_00 : halts (TM_from_str "1RB1RE_1RC1RG_1LD1RC_1RC0RA_1LF1RD_0LA0LF_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904277506 ops=1507562 p=12 *)
Lemma bsim_677_01 : halts (TM_from_str "1RB1RF_0LC1RC_---0RD_1LE0LF_1RD0RA_1LG1RE_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153903156416 ops=1507562 p=12 *)
Lemma bsim_677_02 : halts (TM_from_str "1RB1RF_0LC1RC_---0RD_1LE1RD_1RD0RA_1LG1RE_0LA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.
