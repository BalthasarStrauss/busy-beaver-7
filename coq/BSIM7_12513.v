(* BSIM7_12513.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12513) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35916864140527 ops=30311450 p=7 *)
Lemma bsim_12513_00 : halts (TM_from_str "1RB0RD_0RC1RA_1RD0LG_0RE0LB_1RF0RC_0LC---_1LC1LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30311466). vm_cast_no_check (eq_refl (Some true)). Qed.
