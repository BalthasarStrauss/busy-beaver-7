(* BSIM7_12929.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12929) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84811601201 ops=41404907 p=12 *)
Lemma bsim_12929_00 : halts (TM_from_str "1RB0LC_0LC0RF_1RE1LD_0LC1LC_0RA0RB_1RD0RG_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41404923). vm_cast_no_check (eq_refl (Some true)). Qed.
