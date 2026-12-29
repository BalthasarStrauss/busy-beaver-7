(* BSIM7_11831.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11831) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70065216219553 ops=28447112 p=12 *)
Lemma bsim_11831_00 : halts (TM_from_str "1RB0LA_0RC---_1LD1LE_0LC1LA_1RE1RF_1LG0RG_1LC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28447128). vm_cast_no_check (eq_refl (Some true)). Qed.
