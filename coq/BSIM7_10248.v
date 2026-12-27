(* BSIM7_10248.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10248) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208549665697943 ops=43889323 p=12 *)
Lemma bsim_10248_00 : halts (TM_from_str "1RB0LE_1LC0RB_0RD0LD_1LA1RB_1RF0LF_1RC0LG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43889339). vm_cast_no_check (eq_refl (Some true)). Qed.
