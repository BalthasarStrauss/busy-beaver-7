(* BSIM7_12399.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12399) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2860285018379 ops=39532095 p=12 *)
Lemma bsim_12399_00 : halts (TM_from_str "1RB1LE_1RC1LF_1LD0RC_0LA1LA_0LB1LG_---1RC_1LD0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39532111). vm_cast_no_check (eq_refl (Some true)). Qed.
