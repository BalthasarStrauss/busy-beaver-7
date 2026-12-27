(* BSIM7_5700.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5700) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70368878400942 ops=36184530 p=10 *)
Lemma bsim_5700_00 : halts (TM_from_str "1RB0RC_1LC0RA_1RA1LD_0LC1LE_1RB0LF_0LG1LE_---0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36184546). vm_cast_no_check (eq_refl (Some true)). Qed.
