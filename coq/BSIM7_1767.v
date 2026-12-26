(* BSIM7_1767.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1767) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=111470082231039 ops=26005299 p=12 *)
Lemma bsim_1767_00 : halts (TM_from_str "1RB1RG_1LC0RB_0LE1LD_1LE1RD_0LF0RA_0RA1LB_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26005315). vm_cast_no_check (eq_refl (Some true)). Qed.
