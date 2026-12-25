(* BSIM7_1161.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1161) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16681838039321 ops=20717306 p=12 *)
Lemma bsim_1161_00 : halts (TM_from_str "1RB1RC_1LC1RE_0LD0LB_1RA0LF_0RB1RE_1LG0RA_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20717322). vm_cast_no_check (eq_refl (Some true)). Qed.
