(* BSIM7_7053.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7053) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96358252713536 ops=35362697 p=12 *)
Lemma bsim_7053_00 : halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1LE0RD_0LG0LF_1RB---_0LB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35362713). vm_cast_no_check (eq_refl (Some true)). Qed.
