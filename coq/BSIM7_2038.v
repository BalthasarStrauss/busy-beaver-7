(* BSIM7_2038.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2038) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70065181562442 ops=29313530 p=12 *)
Lemma bsim_2038_00 : halts (TM_from_str "1RB0LA_0RC---_1LD1LE_0LC1LA_1RE1RF_0RG0RG_1LC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29313546). vm_cast_no_check (eq_refl (Some true)). Qed.
