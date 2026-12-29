(* BSIM7_767.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 767) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92340484440 ops=1512869 p=12 *)
Lemma bsim_767_00 : halts (TM_from_str "1RB---_1LC1RF_0LD0RD_1RF1LE_1LC1LG_0RB0RF_0LE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1512885). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92342406307 ops=1512871 p=12 *)
Lemma bsim_767_01 : halts (TM_from_str "1RB1LE_1RC1RF_0RD0LD_1LE1RB_0LA0LE_0RB0RG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1512887). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92342406307 ops=1512871 p=12 *)
Lemma bsim_767_02 : halts (TM_from_str "1RB1LE_1RC1RF_0RD0LD_1LE1RB_0LA0LE_0RB1RG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1512887). vm_cast_no_check (eq_refl (Some true)). Qed.
