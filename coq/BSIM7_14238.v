(* BSIM7_14238.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14238) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26688785671014 ops=21616416 p=12 *)
Lemma bsim_14238_00 : halts (TM_from_str "1RB0LC_1LC0RB_1LF0RD_1RA1LE_0LD1LA_0LD0LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21616432). vm_cast_no_check (eq_refl (Some true)). Qed.
