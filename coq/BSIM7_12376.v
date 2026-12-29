(* BSIM7_12376.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12376) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=309237873381357 ops=35635312 p=12 *)
Lemma bsim_12376_00 : halts (TM_from_str "1RB0LF_1RC1LD_0RD0RE_1LA1LB_0LA1RC_0LB0LG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35635328). vm_cast_no_check (eq_refl (Some true)). Qed.
