(* BSIM7_18261.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18261) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31735653533 ops=22352514 p=3 *)
Lemma bsim_18261_00 : halts (TM_from_str "1RB0LC_0LC0RF_1LA0RD_1RE0LB_1RC1LD_1RA1RG_1LD---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 22352530). vm_cast_no_check (eq_refl (Some true)). Qed.
