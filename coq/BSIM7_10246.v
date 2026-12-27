(* BSIM7_10246.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10246) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208549665697943 ops=43889323 p=12 *)
Lemma bsim_10246_00 : halts (TM_from_str "1RB---_1LC0RB_0RD0LD_1LE1RB_1RB0LF_1RG0LG_1RC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43889339). vm_cast_no_check (eq_refl (Some true)). Qed.
