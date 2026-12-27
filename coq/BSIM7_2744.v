(* BSIM7_2744.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2744) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61057686453 ops=29825407 p=12 *)
Lemma bsim_2744_00 : halts (TM_from_str "1RB1LC_1LC1RG_1LD1LB_1RE0LB_0RB1RF_---1RE_1LA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29825423). vm_cast_no_check (eq_refl (Some true)). Qed.
