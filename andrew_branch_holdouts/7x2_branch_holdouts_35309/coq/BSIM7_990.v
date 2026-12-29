(* BSIM7_990.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 990) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152931161566 ops=1941880 p=12 *)
Lemma bsim_990_00 : halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB0LB_1RE1RG_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1941896). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=203906429196 ops=1941880 p=12 *)
Lemma bsim_990_01 : halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB1RE_1LE1RG_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1941896). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=152930337162 ops=1941880 p=12 *)
Lemma bsim_990_02 : halts (TM_from_str "1RB---_1LC1RF_0LD0LC_1RE1LC_0RB1RE_1RE1RG_1LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1941896). vm_cast_no_check (eq_refl (Some true)). Qed.
