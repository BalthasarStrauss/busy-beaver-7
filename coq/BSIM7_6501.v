(* BSIM7_6501.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6501) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=629495538193249 ops=22490484 p=10 *)
Lemma bsim_6501_00 : halts (TM_from_str "1RB0LG_1LC0RB_1LD1LB_1LE---_1RF1RG_1RG0LF_1RA0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22490500). vm_cast_no_check (eq_refl (Some true)). Qed.
