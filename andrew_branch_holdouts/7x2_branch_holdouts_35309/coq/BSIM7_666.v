(* BSIM7_666.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 666) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902675938 ops=1507562 p=12 *)
Lemma bsim_666_00 : halts (TM_from_str "1RB1RE_1LC1RG_1LD1RC_1RC0RA_1LF1RD_0LA0LF_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902675938 ops=1507562 p=12 *)
Lemma bsim_666_01 : halts (TM_from_str "1RB1RE_1LC1RG_1LD1RC_1RC0RA_1LF1RD_0LA0LF_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902675936 ops=1507562 p=12 *)
Lemma bsim_666_02 : halts (TM_from_str "1RB1RE_1LC1RG_1LD1RC_1RC0RA_1LF1RD_0LA0LF_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.
