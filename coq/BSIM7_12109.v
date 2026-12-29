(* BSIM7_12109.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12109) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54080239145119 ops=23574352 p=12 *)
Lemma bsim_12109_00 : halts (TM_from_str "1RB---_1RC0RB_1RD1RB_0LE1RG_1RF1LE_1RC1LD_0RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23574368). vm_cast_no_check (eq_refl (Some true)). Qed.
