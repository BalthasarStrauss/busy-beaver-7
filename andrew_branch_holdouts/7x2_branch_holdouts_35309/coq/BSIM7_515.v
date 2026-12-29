(* BSIM7_515.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 515) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37413631532 ops=976333 p=12 *)
Lemma bsim_515_00 : halts (TM_from_str "1RB0LC_1RC0LE_1LD---_1LE1LD_1RF0LD_0RA1RG_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 976349). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=270585497685 ops=977950 p=12 *)
Lemma bsim_515_01 : halts (TM_from_str "1RB---_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0RA0RG_1RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 977966). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=270585497692 ops=977950 p=12 *)
Lemma bsim_515_02 : halts (TM_from_str "1RB1LE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 977966). vm_cast_no_check (eq_refl (Some true)). Qed.
