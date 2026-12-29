(* BSIM7_13204.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13204) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21569183952606 ops=31396389 p=12 *)
Lemma bsim_13204_00 : halts (TM_from_str "1RB---_1RC1RF_1LD0RE_1LA1LE_0LG1LF_1LG0RB_1LC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31396405). vm_cast_no_check (eq_refl (Some true)). Qed.
