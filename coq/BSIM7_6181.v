(* BSIM7_6181.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6181) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=576689698038 ops=33612049 p=12 *)
Lemma bsim_6181_00 : halts (TM_from_str "1RB1RD_1LC0LB_0RA1LA_0RE0RF_1RC0LG_1RE0RD_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33612065). vm_cast_no_check (eq_refl (Some true)). Qed.
