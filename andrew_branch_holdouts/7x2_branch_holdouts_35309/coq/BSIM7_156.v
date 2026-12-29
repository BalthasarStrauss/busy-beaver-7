(* BSIM7_156.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 156) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12388126707 ops=477865 p=12 *)
Lemma bsim_156_00 : halts (TM_from_str "1RB---_1RC0LE_1LD1RG_0LE0LD_1RF1RC_0RB1RA_0RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477881). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12388431511 ops=477865 p=12 *)
Lemma bsim_156_01 : halts (TM_from_str "1RB---_1RC0LF_1LD1RG_0RE0LD_0LC0LF_1RG1LA_0RB0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477881). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12388126711 ops=477865 p=12 *)
Lemma bsim_156_02 : halts (TM_from_str "1RB---_1RC0LG_1LD1RF_0LE0LD_1RF1RC_0RB0RG_1RF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477881). vm_cast_no_check (eq_refl (Some true)). Qed.
