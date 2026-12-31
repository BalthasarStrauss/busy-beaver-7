(* BSIM7_16612.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16612) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11674946554284 ops=22455528 p=12 *)
Lemma bsim_16612_00 : halts (TM_from_str "1RB0RD_1LC0LB_1RA0LB_1RE---_1RF0RB_1RC0LG_1LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22455544). vm_cast_no_check (eq_refl (Some true)). Qed.
