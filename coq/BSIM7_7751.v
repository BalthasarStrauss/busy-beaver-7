(* BSIM7_7751.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7751) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57193544069539 ops=29844465 p=12 *)
Lemma bsim_7751_00 : halts (TM_from_str "1RB0LE_0RC1LB_1LD0LF_1RE0RD_1LC0RD_1LG---_1RE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29844481). vm_cast_no_check (eq_refl (Some true)). Qed.
