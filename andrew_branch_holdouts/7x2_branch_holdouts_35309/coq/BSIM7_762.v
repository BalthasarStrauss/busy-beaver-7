(* BSIM7_762.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 762) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92343847735 ops=1507574 p=12 *)
Lemma bsim_762_00 : halts (TM_from_str "1RB0LG_1LC1RF_1LD0LC_1RE0LC_---0RA_0RA0RG_1RF0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92344328207 ops=1507574 p=12 *)
Lemma bsim_762_01 : halts (TM_from_str "1RB0LG_1LC1RF_1RE0LD_1LC0LD_---0LB_0RA0RG_1RF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507590). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92343847735 ops=1507574 p=12 *)
Lemma bsim_762_02 : halts (TM_from_str "1RB0LG_1LC1RF_1RE0LD_1LC0LD_---0RA_0RA0RG_1RF0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507590). vm_cast_no_check (eq_refl (Some true)). Qed.
