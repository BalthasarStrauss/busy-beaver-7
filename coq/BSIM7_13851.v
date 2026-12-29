(* BSIM7_13851.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13851) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33555983914417 ops=22651387 p=12 *)
Lemma bsim_13851_00 : halts (TM_from_str "1RB0RB_1LC1RB_0RF0RD_---1RE_0RB1RA_1RC1LG_1LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22651403). vm_cast_no_check (eq_refl (Some true)). Qed.
