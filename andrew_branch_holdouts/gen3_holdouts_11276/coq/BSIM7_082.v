(* BSIM7_082.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 82) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30065625166 ops=326004 p=12 *)
Lemma bsim_082_00 : halts (TM_from_str "1RB1RG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1LA0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326020). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30065625166 ops=326004 p=12 *)
Lemma bsim_082_01 : halts (TM_from_str "1RB1RG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1LE0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326020). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30065625158 ops=326004 p=12 *)
Lemma bsim_082_02 : halts (TM_from_str "1RB1RG_1LC0RB_0LD0LC_1LE1LB_1RF1RG_1RA0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326020). vm_cast_no_check (eq_refl (Some true)). Qed.
