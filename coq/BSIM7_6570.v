(* BSIM7_6570.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6570) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138581022735098 ops=31408710 p=12 *)
Lemma bsim_6570_00 : halts (TM_from_str "1RB1LG_1RC1RC_0RD0RB_1LE0LA_0LF0LC_---0LA_0LA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31408726). vm_cast_no_check (eq_refl (Some true)). Qed.
