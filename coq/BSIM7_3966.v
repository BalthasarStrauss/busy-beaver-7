(* BSIM7_3966.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3966) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45754769184607 ops=29072587 p=12 *)
Lemma bsim_3966_00 : halts (TM_from_str "1RB0RD_1LC0LB_1RA0LB_1RE---_1LB1RF_1RG0RC_0LA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29072603). vm_cast_no_check (eq_refl (Some true)). Qed.
