(* BSIM7_6630.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6630) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106299642769 ops=37153425 p=10 *)
Lemma bsim_6630_00 : halts (TM_from_str "1RB0RG_0RC1RA_0LD1LE_1LE0LF_0RB0LF_1LC1LD_1LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 37153441). vm_cast_no_check (eq_refl (Some true)). Qed.
