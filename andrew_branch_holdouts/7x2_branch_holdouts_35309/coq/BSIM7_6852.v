(* BSIM7_6852.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6852) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23703315668 ops=221435593 p=11 *)
Lemma bsim_6852_00 : halts (TM_from_str "1RB0RC_1RC0RF_1LD1RA_0LE0LD_1RE0RC_1RA0RG_1RA---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 221435609). vm_cast_no_check (eq_refl (Some true)). Qed.
