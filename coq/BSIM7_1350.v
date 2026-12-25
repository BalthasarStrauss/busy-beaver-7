(* BSIM7_1350.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1350) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81397232865516 ops=22742178 p=12 *)
Lemma bsim_1350_00 : halts (TM_from_str "1RB0LC_0RC0RD_1LA0LC_1RE---_0RF0RG_1RC1RG_0LG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22742194). vm_cast_no_check (eq_refl (Some true)). Qed.
