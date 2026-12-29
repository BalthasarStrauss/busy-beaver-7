(* BSIM7_13053.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13053) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37401729782 ops=32437162 p=12 *)
Lemma bsim_13053_00 : halts (TM_from_str "1RB0RF_1LC1LE_0LE0LD_1RA1LD_---1RD_1LG1RF_0LG1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32437178). vm_cast_no_check (eq_refl (Some true)). Qed.
