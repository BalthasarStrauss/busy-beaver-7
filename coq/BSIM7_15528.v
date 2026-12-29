(* BSIM7_15528.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15528) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90241382693 ops=26699324 p=12 *)
Lemma bsim_15528_00 : halts (TM_from_str "1RB1LB_0RC1RF_0LD1RA_1RC1LE_0LG1LD_0LC0RD_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26699340). vm_cast_no_check (eq_refl (Some true)). Qed.
