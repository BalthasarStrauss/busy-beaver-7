(* BSIM7_2436.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2436) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115468075038181 ops=33607871 p=12 *)
Lemma bsim_2436_00 : halts (TM_from_str "1RB0RF_1LC1RF_1RE0LD_1LC0LD_1RA0RC_0RC0RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33607887). vm_cast_no_check (eq_refl (Some true)). Qed.
