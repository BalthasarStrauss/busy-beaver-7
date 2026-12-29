(* BSIM7_7575.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7575) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20631299117 ops=389878969 p=12 *)
Lemma bsim_7575_00 : halts (TM_from_str "1RB---_1LC0LG_0RD0LC_0LB1RE_0RF1RA_1RC0RB_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 389878985). vm_cast_no_check (eq_refl (Some true)). Qed.
