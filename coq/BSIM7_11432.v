(* BSIM7_11432.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11432) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=151380770177243 ops=47350892 p=12 *)
Lemma bsim_11432_00 : halts (TM_from_str "1RB0LE_1LC0RG_1RD0LC_0RE---_1LB1RF_1RA0RA_0RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47350908). vm_cast_no_check (eq_refl (Some true)). Qed.
