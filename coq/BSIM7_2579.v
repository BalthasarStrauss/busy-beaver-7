(* BSIM7_2579.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2579) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41744681391 ops=26588700 p=12 *)
Lemma bsim_2579_00 : halts (TM_from_str "1RB---_1LC0RB_0RF0LD_1LE1RD_1LC0LG_1RF1RB_0LC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26588716). vm_cast_no_check (eq_refl (Some true)). Qed.
