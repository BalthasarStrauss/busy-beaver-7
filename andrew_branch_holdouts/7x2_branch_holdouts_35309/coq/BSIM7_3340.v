(* BSIM7_3340.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3340) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56682362480697 ops=29710833 p=12 *)
Lemma bsim_3340_00 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1LA_0LE0LG_1RF0RC_0LC1RB_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29710849). vm_cast_no_check (eq_refl (Some true)). Qed.
