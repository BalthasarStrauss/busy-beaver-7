(* BSIM7_682.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 682) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902996247 ops=1507563 p=12 *)
Lemma bsim_682_00 : halts (TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0LC0LG_1RA1LB_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902996241 ops=1507563 p=12 *)
Lemma bsim_682_01 : halts (TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0LC0LG_1RA1LB_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902996243 ops=1507563 p=12 *)
Lemma bsim_682_02 : halts (TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0LC1LG_1RA1LB_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
