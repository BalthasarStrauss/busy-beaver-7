(* BSIM7_6844.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6844) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22724367638 ops=25697409 p=12 *)
Lemma bsim_6844_00 : halts (TM_from_str "1RB1LC_0RC0LC_1RD0LA_1LE1RC_1RB1LF_0LE0LG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25697425). vm_cast_no_check (eq_refl (Some true)). Qed.
