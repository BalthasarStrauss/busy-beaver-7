(* BSIM7_9282.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9282) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=588120209360 ops=41645920 p=8 *)
Lemma bsim_9282_00 : halts (TM_from_str "1RB0RF_1RC0RB_1LD1RA_0LE0LD_1RE1LF_0RC0RG_---1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41645936). vm_cast_no_check (eq_refl (Some true)). Qed.
