(* BSIM7_521.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 521) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12714369274 ops=1036224 p=12 *)
Lemma bsim_521_00 : halts (TM_from_str "1RB0RG_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB1LF_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1036240). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12714369286 ops=1036224 p=12 *)
Lemma bsim_521_01 : halts (TM_from_str "1RB0RG_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB1LF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1036240). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12714369292 ops=1036224 p=12 *)
Lemma bsim_521_02 : halts (TM_from_str "1RB0RG_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB1LF_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1036240). vm_cast_no_check (eq_refl (Some true)). Qed.
