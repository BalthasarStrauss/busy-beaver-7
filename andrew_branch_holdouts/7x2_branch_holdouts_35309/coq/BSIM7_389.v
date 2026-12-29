(* BSIM7_389.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 389) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20269480118 ops=706632 p=12 *)
Lemma bsim_389_00 : halts (TM_from_str "1RB---_1LC0RA_1RE1LD_0LC0LD_1RF1RB_0RG0LG_1LD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706648). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20269180000 ops=706632 p=12 *)
Lemma bsim_389_01 : halts (TM_from_str "1RB---_1LC0RA_1RE1LD_0LC0LD_1RF1RB_0RG1RF_1LD1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706648). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20269930330 ops=706636 p=12 *)
Lemma bsim_389_02 : halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB0LB_1RE0RG_1LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 706652). vm_cast_no_check (eq_refl (Some true)). Qed.
