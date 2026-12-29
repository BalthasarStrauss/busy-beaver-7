(* BSIM7_4946.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4946) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=329698607399879 ops=68814843 p=12 *)
Lemma bsim_4946_00 : halts (TM_from_str "1RB1RD_1RC1LG_1LD0RA_1RE0LD_1RF0RG_0LB0LC_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 68814859). vm_cast_no_check (eq_refl (Some true)). Qed.
