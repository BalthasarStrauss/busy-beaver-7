(* BSIM7_1011.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1011) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53161162827 ops=2052692 p=8 *)
Lemma bsim_1011_00 : halts (TM_from_str "1RB1RC_1LC1LB_1LD0RA_1RC1LE_0LF0RG_0LB1LA_---1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 2052708). vm_cast_no_check (eq_refl (Some true)). Qed.
