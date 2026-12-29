(* BSIM7_683.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 683) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153902996225 ops=1507563 p=12 *)
Lemma bsim_683_00 : halts (TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0LC1LG_1RA1LB_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902996231 ops=1507563 p=12 *)
Lemma bsim_683_01 : halts (TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0LC1LG_1RA1LB_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153902996239 ops=1507563 p=12 *)
Lemma bsim_683_02 : halts (TM_from_str "1RB0RA_0LC0LD_1LF0RD_1LE0RC_0LC1LG_1RA1LB_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507579). vm_cast_no_check (eq_refl (Some true)). Qed.
