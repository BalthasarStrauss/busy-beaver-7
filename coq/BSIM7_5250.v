(* BSIM7_5250.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5250) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77537184902773 ops=27671861 p=12 *)
Lemma bsim_5250_00 : halts (TM_from_str "1RB---_1RC0RF_1LD0RF_1LB1LE_0LG1LA_0RB1RF_0LC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27671877). vm_cast_no_check (eq_refl (Some true)). Qed.
