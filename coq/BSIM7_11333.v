(* BSIM7_11333.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11333) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=244092622809 ops=46899078 p=12 *)
Lemma bsim_11333_00 : halts (TM_from_str "1RB1RF_0LC0LD_1RD1LB_1RE1LF_1LC0RA_1RG0RD_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46899094). vm_cast_no_check (eq_refl (Some true)). Qed.
