(* BSIM7_10189.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10189) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84815775179 ops=40360561 p=12 *)
Lemma bsim_10189_00 : halts (TM_from_str "1RB0LG_0RC1RC_1LD1RB_0LE0LF_1LF0RC_0RC0LA_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40360577). vm_cast_no_check (eq_refl (Some true)). Qed.
