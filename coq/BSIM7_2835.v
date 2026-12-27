(* BSIM7_2835.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2835) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138547229828566 ops=35633330 p=12 *)
Lemma bsim_2835_00 : halts (TM_from_str "1RB0RC_1LC---_0RE0LD_1RE0LF_1RF0RG_1LD1RF_1RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35633346). vm_cast_no_check (eq_refl (Some true)). Qed.
