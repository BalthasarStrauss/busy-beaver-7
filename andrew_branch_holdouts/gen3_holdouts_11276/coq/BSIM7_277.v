(* BSIM7_277.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 277) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=270585497695 ops=977950 p=12 *)
Lemma bsim_277_00 : halts (TM_from_str "1RB1LE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1RG0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 977966). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=270585497692 ops=977950 p=12 *)
Lemma bsim_277_01 : halts (TM_from_str "1RB1LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 977966). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=270585497684 ops=977950 p=12 *)
Lemma bsim_277_02 : halts (TM_from_str "1RB1RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1LD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 977966). vm_cast_no_check (eq_refl (Some true)). Qed.
