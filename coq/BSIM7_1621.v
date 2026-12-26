(* BSIM7_1621.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1621) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59741144576020 ops=25058444 p=12 *)
Lemma bsim_1621_00 : halts (TM_from_str "1RB0LC_0RC1RA_1RD0RD_1RE0LD_1RF0LB_1LG0RG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25058460). vm_cast_no_check (eq_refl (Some true)). Qed.
