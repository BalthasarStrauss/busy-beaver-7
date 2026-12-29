(* BSIM7_522.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 522) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12714369274 ops=1036224 p=12 *)
Lemma bsim_522_00 : halts (TM_from_str "1RB1RG_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB1LF_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1036240). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12714369268 ops=1036224 p=12 *)
Lemma bsim_522_01 : halts (TM_from_str "1RB1RG_1RC0LE_0RD0LD_1RE0RA_1LB1RF_0LB1LF_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1036240). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12715325529 ops=1037366 p=12 *)
Lemma bsim_522_02 : halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC0RG_0LC1LF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1037382). vm_cast_no_check (eq_refl (Some true)). Qed.
