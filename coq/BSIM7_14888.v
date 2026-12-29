(* BSIM7_14888.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14888) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22641410891 ops=25565639 p=12 *)
Lemma bsim_14888_00 : halts (TM_from_str "1RB1LC_0LC1RE_1LA0RD_1LB1RC_0RB0RF_---1RG_0LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25565655). vm_cast_no_check (eq_refl (Some true)). Qed.
