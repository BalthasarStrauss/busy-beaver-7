(* BSIM7_9722.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9722) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2424683156590 ops=40916415 p=7 *)
Lemma bsim_9722_00 : halts (TM_from_str "1RB0RC_1LC0LF_1RG0LD_1RE1RF_1LF---_1RA0LF_0RA0RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40916431). vm_cast_no_check (eq_refl (Some true)). Qed.
