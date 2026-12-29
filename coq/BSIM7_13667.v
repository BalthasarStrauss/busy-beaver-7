(* BSIM7_13667.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13667) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23241221386376 ops=20208327 p=12 *)
Lemma bsim_13667_00 : halts (TM_from_str "1RB1LF_0LC0LE_0RA0RD_1RE1RG_1LB1LC_0LB1RE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20208343). vm_cast_no_check (eq_refl (Some true)). Qed.
