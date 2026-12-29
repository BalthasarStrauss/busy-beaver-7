(* BSIM7_4102.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4102) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75091388005896 ops=43579488 p=12 *)
Lemma bsim_4102_00 : halts (TM_from_str "1RB1RE_1LC0RC_1RE0LD_1LB0LF_0RE0RA_1RB0LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43579504). vm_cast_no_check (eq_refl (Some true)). Qed.
