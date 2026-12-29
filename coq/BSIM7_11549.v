(* BSIM7_11549.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11549) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44886924040 ops=29122344 p=12 *)
Lemma bsim_11549_00 : halts (TM_from_str "1RB0RG_1LC1RA_0LE1RD_0RF1LE_0RA0LF_1LC1RD_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29122360). vm_cast_no_check (eq_refl (Some true)). Qed.
