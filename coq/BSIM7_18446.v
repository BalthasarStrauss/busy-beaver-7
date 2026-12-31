(* BSIM7_18446.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18446) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63769958546 ops=23245627 p=12 *)
Lemma bsim_18446_00 : halts (TM_from_str "1RB1RC_1LC0RB_0RA0LD_1LE1LF_0RF1LG_1LA0LB_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23245643). vm_cast_no_check (eq_refl (Some true)). Qed.
