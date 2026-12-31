(* BSIM7_17908.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17908) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25013816799373 ops=21843022 p=12 *)
Lemma bsim_17908_00 : halts (TM_from_str "1RB---_1RC1RD_1LC0RB_0RE1RA_1RF1RB_1LG0LF_1RD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21843038). vm_cast_no_check (eq_refl (Some true)). Qed.
