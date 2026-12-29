(* BSIM7_4118.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4118) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43839511413 ops=44008951 p=12 *)
Lemma bsim_4118_00 : halts (TM_from_str "1RB0RF_0RC1RG_1RD---_0LE0LE_1RA1LE_1LD1RF_1LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44008967). vm_cast_no_check (eq_refl (Some true)). Qed.
