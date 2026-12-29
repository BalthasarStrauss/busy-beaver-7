(* BSIM7_11720.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11720) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69546484680145 ops=23454727 p=12 *)
Lemma bsim_11720_00 : halts (TM_from_str "1RB0LG_0RC0RB_1LD0LF_1LE---_1LF1LC_1RA0LA_0LE1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23454743). vm_cast_no_check (eq_refl (Some true)). Qed.
