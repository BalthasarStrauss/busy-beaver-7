(* BSIM7_275.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 275) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=270585497690 ops=977950 p=12 *)
Lemma bsim_275_00 : halts (TM_from_str "1RB0LG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1RE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 977966). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=270585497682 ops=977950 p=12 *)
Lemma bsim_275_01 : halts (TM_from_str "1RB0RE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_---0RA_1LB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 977966). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=270585497694 ops=977950 p=12 *)
Lemma bsim_275_02 : halts (TM_from_str "1RB1LE_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0LE0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 977966). vm_cast_no_check (eq_refl (Some true)). Qed.
