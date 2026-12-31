(* BSIM7_16548.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16548) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8126465739302 ops=22295032 p=7 *)
Lemma bsim_16548_00 : halts (TM_from_str "1RB1LB_1RC0LB_0RD1RG_1LE1RD_0LA1RF_0LA0RE_1LD---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 22295048). vm_cast_no_check (eq_refl (Some true)). Qed.
