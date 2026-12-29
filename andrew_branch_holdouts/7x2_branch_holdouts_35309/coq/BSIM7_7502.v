(* BSIM7_7502.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7502) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19032905571 ops=359681867 p=12 *)
Lemma bsim_7502_00 : halts (TM_from_str "1RB---_1LC0LG_0RD0LC_0LB1RE_0RF1RA_1RC0RB_0RC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 359681883). vm_cast_no_check (eq_refl (Some true)). Qed.
