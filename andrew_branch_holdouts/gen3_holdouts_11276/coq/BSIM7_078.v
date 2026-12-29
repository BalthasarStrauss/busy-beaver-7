(* BSIM7_078.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 78) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30065625214 ops=326004 p=12 *)
Lemma bsim_078_00 : halts (TM_from_str "1RB1LD_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0LB0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326020). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30065625182 ops=326004 p=12 *)
Lemma bsim_078_01 : halts (TM_from_str "1RB1LD_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0RA0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326020). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=30065625166 ops=326004 p=12 *)
Lemma bsim_078_02 : halts (TM_from_str "1RB1LD_1LC0RB_0LD0LC_1LE1LB_1RF1RG_0RE0RA_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 326020). vm_cast_no_check (eq_refl (Some true)). Qed.
