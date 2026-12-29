(* BSIM7_2109.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2109) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6379685428604 ops=8652722 p=8 *)
Lemma bsim_2109_00 : halts (TM_from_str "1RB0RC_1LC0RE_0LD1LB_1RA0LG_1RF0LB_1RA0RF_0LA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 8652738). vm_cast_no_check (eq_refl (Some true)). Qed.
