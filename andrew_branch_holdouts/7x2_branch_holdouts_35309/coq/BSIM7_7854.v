(* BSIM7_7854.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7854) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9792261225270904 ops=530650087 p=12 *)
Lemma bsim_7854_00 : halts (TM_from_str "1RB---_1LC1RA_1LE1RD_1RG0RB_0LF0LE_0RD1LE_0RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 530650103). vm_cast_no_check (eq_refl (Some true)). Qed.
