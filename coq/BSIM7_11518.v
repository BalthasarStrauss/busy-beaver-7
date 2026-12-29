(* BSIM7_11518.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11518) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76016606576152 ops=24148635 p=12 *)
Lemma bsim_11518_00 : halts (TM_from_str "1RB1LF_1LC0RB_1LD1LA_0RE0LE_0LA1RB_0LE0LG_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24148651). vm_cast_no_check (eq_refl (Some true)). Qed.
