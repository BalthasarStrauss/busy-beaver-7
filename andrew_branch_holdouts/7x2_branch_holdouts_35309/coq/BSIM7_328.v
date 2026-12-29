(* BSIM7_328.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 328) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120260790330 ops=651976 p=12 *)
Lemma bsim_328_00 : halts (TM_from_str "1RB1LB_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 651992). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=120260790330 ops=651976 p=12 *)
Lemma bsim_328_01 : halts (TM_from_str "1RB1LB_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 651992). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=120260790330 ops=651976 p=12 *)
Lemma bsim_328_02 : halts (TM_from_str "1RB1RB_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 651992). vm_cast_no_check (eq_refl (Some true)). Qed.
