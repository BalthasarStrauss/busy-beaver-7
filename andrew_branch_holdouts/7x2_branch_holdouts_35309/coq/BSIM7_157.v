(* BSIM7_157.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 157) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12388939505 ops=477865 p=12 *)
Lemma bsim_157_00 : halts (TM_from_str "1RB---_1RC0LG_1LD1RF_0RE0LD_0LC1LF_0RB0RG_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477881). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12388939505 ops=477865 p=12 *)
Lemma bsim_157_01 : halts (TM_from_str "1RB---_1RC0LG_1LD1RF_0RE0LD_0LC1LF_0RB0RG_1RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477881). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12388583911 ops=477865 p=12 *)
Lemma bsim_157_02 : halts (TM_from_str "1RB---_1RC0LG_1LD1RF_0RE0LD_0LC1LF_0RB0RG_1RF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477881). vm_cast_no_check (eq_refl (Some true)). Qed.
