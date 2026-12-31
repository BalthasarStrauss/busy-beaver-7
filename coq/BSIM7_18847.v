(* BSIM7_18847.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18847) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29887285137762 ops=25152208 p=10 *)
Lemma bsim_18847_00 : halts (TM_from_str "1RB0LE_0LC1RF_1LD0RC_1RE1LA_1LG0LB_1RC---_1LC0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25152224). vm_cast_no_check (eq_refl (Some true)). Qed.
