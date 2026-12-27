(* BSIM7_7332.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7332) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5737162876018 ops=20533344 p=12 *)
Lemma bsim_7332_00 : halts (TM_from_str "1RB1LF_1LC0RD_1LC1LA_0RB0RE_0RD1RE_1LG0LF_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20533360). vm_cast_no_check (eq_refl (Some true)). Qed.
