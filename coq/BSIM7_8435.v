(* BSIM7_8435.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8435) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=362868942389654 ops=39750046 p=9 *)
Lemma bsim_8435_00 : halts (TM_from_str "1RB0LB_0LC1RD_1LA0RD_1RC0RE_1LB1RF_1RG0RD_1RA---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 39750062). vm_cast_no_check (eq_refl (Some true)). Qed.
