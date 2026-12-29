(* BSIM7_313.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 313) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12218777150 ops=622775 p=12 *)
Lemma bsim_313_00 : halts (TM_from_str "1RB---_0LC1LG_1LD1RC_1RE1LB_1RF0RE_0LD0RE_0LB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 622791). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12218777147 ops=622775 p=12 *)
Lemma bsim_313_01 : halts (TM_from_str "1RB---_0LC1LG_1LD1RC_1RE1LB_1RF0RE_0LD0RE_0LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 622791). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16291586389 ops=622775 p=12 *)
Lemma bsim_313_02 : halts (TM_from_str "1RB---_1LC1RB_0RE1LD_0LB1LG_1RF1LE_0LC0RF_0LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 622791). vm_cast_no_check (eq_refl (Some true)). Qed.
