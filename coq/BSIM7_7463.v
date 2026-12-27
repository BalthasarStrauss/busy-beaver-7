(* BSIM7_7463.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7463) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26689643810370 ops=22657279 p=12 *)
Lemma bsim_7463_00 : halts (TM_from_str "1RB0LG_1LB1LC_0LD1RE_1LA1RF_1RC0RE_1RD0RB_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22657295). vm_cast_no_check (eq_refl (Some true)). Qed.
