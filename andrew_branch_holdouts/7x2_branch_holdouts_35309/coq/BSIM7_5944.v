(* BSIM7_5944.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5944) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148060109891 ops=88784010 p=9 *)
Lemma bsim_5944_00 : halts (TM_from_str "1RB0LG_1LB1RC_0LD1RC_---1RE_1RF1LE_1LA0RB_0RD0LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 88784026). vm_cast_no_check (eq_refl (Some true)). Qed.
