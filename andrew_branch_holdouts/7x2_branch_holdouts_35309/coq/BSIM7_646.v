(* BSIM7_646.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 646) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902195450 ops=1507562 p=12 *)
Lemma bsim_646_00 : halts (TM_from_str "1RB0RE_1LC0RA_---0RD_1RF1LE_1RC0LG_1LE1RB_1LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902195450 ops=1507562 p=12 *)
Lemma bsim_646_01 : halts (TM_from_str "1RB0RE_1LC0RA_---0RD_1RF1LE_1RC0LG_1LG1RB_1LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92342886800 ops=1507562 p=12 *)
Lemma bsim_646_02 : halts (TM_from_str "1RB0RF_0RC0RA_1RD0LA_1LE1RB_1LF0LE_0RG0LE_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507578). vm_cast_no_check (eq_refl (Some true)). Qed.
