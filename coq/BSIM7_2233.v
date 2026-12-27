(* BSIM7_2233.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2233) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55379762244818 ops=31423192 p=12 *)
Lemma bsim_2233_00 : halts (TM_from_str "1RB---_1RC1LG_0RD0LF_1RE0RF_1RF0RG_0LC1LF_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31423208). vm_cast_no_check (eq_refl (Some true)). Qed.
