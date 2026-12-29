(* BSIM7_13693.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13693) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7429297636591 ops=20918470 p=12 *)
Lemma bsim_13693_00 : halts (TM_from_str "1RB0RC_1LC0RG_0LE1RD_0RC0RB_1RA1LF_0LE0LF_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20918486). vm_cast_no_check (eq_refl (Some true)). Qed.
