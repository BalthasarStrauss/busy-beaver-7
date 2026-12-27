(* BSIM7_9798.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9798) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73946883386 ops=42951643 p=12 *)
Lemma bsim_9798_00 : halts (TM_from_str "1RB1RG_1RC1RA_0RD0RF_1LE1RC_0LF0LD_1LA0LD_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42951659). vm_cast_no_check (eq_refl (Some true)). Qed.
