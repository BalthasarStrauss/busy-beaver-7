(* BSIM7_10785.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10785) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112243439610531 ops=45272490 p=12 *)
Lemma bsim_10785_00 : halts (TM_from_str "1RB1RA_1RC0RD_0LD0RA_1LG1LE_0LC0LF_0RA1LC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45272506). vm_cast_no_check (eq_refl (Some true)). Qed.
