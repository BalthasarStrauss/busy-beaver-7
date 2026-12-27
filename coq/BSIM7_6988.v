(* BSIM7_6988.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6988) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41700319914334 ops=28231151 p=12 *)
Lemma bsim_6988_00 : halts (TM_from_str "1RB1LE_1RC0RC_0RD0RC_1LE1LB_0LF0LG_0LB1LA_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28231167). vm_cast_no_check (eq_refl (Some true)). Qed.
