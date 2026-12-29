(* BSIM7_312.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 312) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12218777150 ops=622775 p=12 *)
Lemma bsim_312_00 : halts (TM_from_str "1RB---_0LC1LG_1LD1RC_1RE1LB_0LD0RF_1RE0RF_0LB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 622791). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12218777147 ops=622775 p=12 *)
Lemma bsim_312_01 : halts (TM_from_str "1RB---_0LC1LG_1LD1RC_1RE1LB_0LD0RF_1RE0RF_0LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 622791). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12218777147 ops=622775 p=12 *)
Lemma bsim_312_02 : halts (TM_from_str "1RB---_0LC1LG_1LD1RC_1RE1LB_1RF0RE_0LD0RE_0LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 622791). vm_cast_no_check (eq_refl (Some true)). Qed.
