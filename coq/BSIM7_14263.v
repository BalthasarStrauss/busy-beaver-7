(* BSIM7_14263.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14263) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48756620216998 ops=24259516 p=12 *)
Lemma bsim_14263_00 : halts (TM_from_str "1RB1LA_1RC0LD_0LA0RC_1LF1LE_1LB0LA_1LC0LG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24259532). vm_cast_no_check (eq_refl (Some true)). Qed.
