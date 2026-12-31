(* BSIM7_18289.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18289) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7330526082944 ops=22401861 p=12 *)
Lemma bsim_18289_00 : halts (TM_from_str "1RB---_1LC0RA_1RE0LD_1RC0LF_1RB0RD_0LB0LG_1LD0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22401877). vm_cast_no_check (eq_refl (Some true)). Qed.
