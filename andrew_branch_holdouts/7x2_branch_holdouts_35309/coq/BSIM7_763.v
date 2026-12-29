(* BSIM7_763.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 763) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92344968817 ops=1507574 p=12 *)
Lemma bsim_763_00 : halts (TM_from_str "1RB1LC_1LC1RF_1RE0LD_1LC0LD_---0LB_0RA0RG_1RF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92343847735 ops=1507574 p=12 *)
Lemma bsim_763_01 : halts (TM_from_str "1RB1LC_1LC1RF_1RE0LD_1LC0LD_---0RA_0RA0RG_1RF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=153904597787 ops=1507574 p=12 *)
Lemma bsim_763_02 : halts (TM_from_str "1RB1LC_1LC1RF_1RE0LD_1LC0LD_---0RA_1LE0RG_1RF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507590). vm_cast_no_check (eq_refl (Some true)). Qed.
