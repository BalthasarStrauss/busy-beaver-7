(* BSIM7_2336.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2336) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10704681098 ops=14126263 p=8 *)
Lemma bsim_2336_00 : halts (TM_from_str "1RB---_0LC0LG_1RE0LD_1LB1RF_1RF1LA_0RD0RB_1LC0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 14126279). vm_cast_no_check (eq_refl (Some true)). Qed.
