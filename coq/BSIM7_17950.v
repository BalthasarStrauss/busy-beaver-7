(* BSIM7_17950.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17950) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29790573710761 ops=22809966 p=12 *)
Lemma bsim_17950_00 : halts (TM_from_str "1RB---_0RC1RB_1LD0LC_1RE0LC_0RF0RD_1RG0RA_1RC1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22809982). vm_cast_no_check (eq_refl (Some true)). Qed.
