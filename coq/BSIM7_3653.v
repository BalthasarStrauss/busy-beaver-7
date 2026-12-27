(* BSIM7_3653.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3653) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64844078300 ops=21108471 p=12 *)
Lemma bsim_3653_00 : halts (TM_from_str "1RB1LD_1LC1LE_1LA1RC_1RA0LB_0LG0LF_1RF0RC_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21108487). vm_cast_no_check (eq_refl (Some true)). Qed.
