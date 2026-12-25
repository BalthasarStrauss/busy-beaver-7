(* BSIM7_1077.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1077) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119760756347345 ops=20760785 p=12 *)
Lemma bsim_1077_00 : halts (TM_from_str "1RB0LA_0LB1RC_1RD---_1RE1RD_0RF1RG_0LG1RF_1LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760801). vm_cast_no_check (eq_refl (Some true)). Qed.
