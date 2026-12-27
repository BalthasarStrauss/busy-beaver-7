(* BSIM7_9580.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9580) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24276729614 ops=21382333 p=12 *)
Lemma bsim_9580_00 : halts (TM_from_str "1RB1LC_0RC1LE_1RD0LA_1LB1RC_0RD1LF_---1LG_0LB0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21382349). vm_cast_no_check (eq_refl (Some true)). Qed.
