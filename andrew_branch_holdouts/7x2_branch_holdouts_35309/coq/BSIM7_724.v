(* BSIM7_724.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 724) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902996239 ops=1507565 p=12 *)
Lemma bsim_724_00 : halts (TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0LC1LG_1RA1LB_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904117325 ops=1507565 p=12 *)
Lemma bsim_724_01 : halts (TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0RF1LG_1RA1LB_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92342886803 ops=1507565 p=12 *)
Lemma bsim_724_02 : halts (TM_from_str "1RB0RA_0LC0RA_---0RD_1LE0LB_0LF0LD_1LG0RD_1RA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.
