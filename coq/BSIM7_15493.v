(* BSIM7_15493.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15493) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55878238651 ops=25429680 p=12 *)
Lemma bsim_15493_00 : halts (TM_from_str "1RB1LG_1RC0LE_1RD0RB_0LE---_1RF1LE_1LB1RG_0RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25429696). vm_cast_no_check (eq_refl (Some true)). Qed.
