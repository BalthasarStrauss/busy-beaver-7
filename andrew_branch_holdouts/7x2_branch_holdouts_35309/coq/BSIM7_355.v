(* BSIM7_355.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 355) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61444186355 ops=684651 p=12 *)
Lemma bsim_355_00 : halts (TM_from_str "1RB1RD_1RC1LG_0LA0RC_1LE1LC_1LB0LF_0LD1LF_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 684667). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61444186357 ops=684653 p=12 *)
Lemma bsim_355_01 : halts (TM_from_str "1RB1RD_1RC1LG_0LA0RC_1LE1LC_1LB0LF_0LD1LF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 684669). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61444186359 ops=684653 p=12 *)
Lemma bsim_355_02 : halts (TM_from_str "1RB1RD_1RC1LG_0LA0RC_1LE1LC_1LB0LF_0LD1LF_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 684669). vm_cast_no_check (eq_refl (Some true)). Qed.
