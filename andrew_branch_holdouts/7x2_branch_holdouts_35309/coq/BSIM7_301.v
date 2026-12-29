(* BSIM7_301.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 301) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=17022931698 ops=573822 p=8 *)
Lemma bsim_301_00 : halts (TM_from_str "1RB0LE_0RC0RG_1LD1RF_0LA0RD_1LD1LA_1RC1LB_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 573838). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17023024086 ops=573822 p=8 *)
Lemma bsim_301_01 : halts (TM_from_str "1RB0LE_0RC0RG_1LD1RF_0LA0RD_1LD1LA_1RC1LE_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 573838). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17022931700 ops=573822 p=8 *)
Lemma bsim_301_02 : halts (TM_from_str "1RB0LE_0RC0RG_1LD1RF_0LA0RD_1LD1LA_1RC1LE_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 573838). vm_cast_no_check (eq_refl (Some true)). Qed.
