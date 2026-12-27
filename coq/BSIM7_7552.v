(* BSIM7_7552.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7552) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10829389998387 ops=24266814 p=8 *)
Lemma bsim_7552_00 : halts (TM_from_str "1RB---_1LC0RA_1RF1RD_0RG0RE_1RC0LF_0LE1LE_0RB1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24266830). vm_cast_no_check (eq_refl (Some true)). Qed.
