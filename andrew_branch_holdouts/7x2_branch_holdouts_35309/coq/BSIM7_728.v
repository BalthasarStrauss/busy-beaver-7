(* BSIM7_728.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 728) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92342406331 ops=1507565 p=12 *)
Lemma bsim_728_00 : halts (TM_from_str "1RB0RA_1LC0RA_---0LD_1LE1RB_1RB1LF_0LD0LG_1LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902195447 ops=1507565 p=12 *)
Lemma bsim_728_01 : halts (TM_from_str "1RB0RA_1LC0RA_---0LD_1LE1RB_1RB1LF_1RC0LG_1LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92342886803 ops=1507565 p=12 *)
Lemma bsim_728_02 : halts (TM_from_str "1RB0RA_1LC0RA_---0RD_1RA1LE_0LF0LG_1LD0RG_1LE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.
