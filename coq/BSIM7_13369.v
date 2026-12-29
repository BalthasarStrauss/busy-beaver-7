(* BSIM7_13369.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13369) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16802596749696 ops=27941363 p=8 *)
Lemma bsim_13369_00 : halts (TM_from_str "1RB---_1LC0RG_0LC0LD_1LE0RA_1RF1RC_0RA1RE_0RB1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27941379). vm_cast_no_check (eq_refl (Some true)). Qed.
