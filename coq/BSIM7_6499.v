(* BSIM7_6499.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6499) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43086018905823 ops=22202484 p=10 *)
Lemma bsim_6499_00 : halts (TM_from_str "1RB0RB_1LC1RA_1LD1RC_0LA0LE_1LF1LD_1RG0RA_---0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22202500). vm_cast_no_check (eq_refl (Some true)). Qed.
