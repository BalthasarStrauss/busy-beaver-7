(* BSIM7_16653.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16653) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33555971922379 ops=22651387 p=12 *)
Lemma bsim_16653_00 : halts (TM_from_str "1RB0LD_1LC1RB_1LF0RD_---1RE_0RB1RA_1RC1LG_1LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22651403). vm_cast_no_check (eq_refl (Some true)). Qed.
