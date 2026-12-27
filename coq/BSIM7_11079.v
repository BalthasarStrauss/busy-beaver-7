(* BSIM7_11079.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11079) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47019132960488 ops=29575849 p=12 *)
Lemma bsim_11079_00 : halts (TM_from_str "1RB0RA_1LC0LE_0LD0RD_1RA1LB_1LF0RD_1LC1LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29575865). vm_cast_no_check (eq_refl (Some true)). Qed.
