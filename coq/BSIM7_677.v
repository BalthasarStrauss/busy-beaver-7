(* BSIM7_677.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 677) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18102132548573 ops=22538469 p=12 *)
Lemma bsim_677_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LD_0RF1RF_1RA0RG_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22538485). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46810977136858 ops=22757232 p=12 *)
Lemma bsim_677_01 : halts (TM_from_str "1RB1LG_0LC0RF_0LD0LD_1LE---_1LA1RE_0RA1RF_1LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22757248). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=4468472141720 ops=22844492 p=12 *)
Lemma bsim_677_02 : halts (TM_from_str "1RB0LC_0LC1RF_1LC0LD_0LE1LF_1RA---_1LA0RG_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22844508). vm_cast_no_check (eq_refl (Some true)). Qed.
