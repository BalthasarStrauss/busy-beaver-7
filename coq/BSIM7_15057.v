(* BSIM7_15057.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15057) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22876795643838 ops=24312647 p=12 *)
Lemma bsim_15057_00 : halts (TM_from_str "1RB0RC_1RC0RG_1RD1RA_1LE0RA_0LF0LE_1LC1LE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24312663). vm_cast_no_check (eq_refl (Some true)). Qed.
