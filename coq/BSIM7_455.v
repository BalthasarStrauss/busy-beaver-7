(* BSIM7_455.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 455) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=427175659698 ops=50712685 p=9 *)
Lemma bsim_455_00 : halts (TM_from_str "1RB0RA_1LC0RA_1RA1LD_0LE---_0LF1LG_0LB0RA_1RB1LD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 50712701). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=597983830660 ops=50712685 p=9 *)
Lemma bsim_455_01 : halts (TM_from_str "1RB0RA_1LC1LG_1RF1LD_0LE---_0LF0RF_0LG0RA_1LC1RE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 50712701). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=427175659698 ops=50712685 p=9 *)
Lemma bsim_455_02 : halts (TM_from_str "1RB0RG_1LC0RA_1RB1LD_0LE---_0LF1LC_0LB0RG_1RB0RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 50712701). vm_cast_no_check (eq_refl (Some true)). Qed.
