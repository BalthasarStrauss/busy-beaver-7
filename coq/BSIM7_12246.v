(* BSIM7_12246.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12246) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18062523069874 ops=20684227 p=12 *)
Lemma bsim_12246_00 : halts (TM_from_str "1RB1LE_0LC0RD_0LE1LA_0RC1RB_1RF1LB_1LG1RG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20684243). vm_cast_no_check (eq_refl (Some true)). Qed.
