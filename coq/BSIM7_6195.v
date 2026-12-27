(* BSIM7_6195.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6195) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66143459034 ops=36724134 p=12 *)
Lemma bsim_6195_00 : halts (TM_from_str "1RB1RF_0RC0RD_0LD1LE_1LD0LE_1RA1LE_1RG0RB_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36724150). vm_cast_no_check (eq_refl (Some true)). Qed.
