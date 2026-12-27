(* BSIM7_2927.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2927) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158332706924113 ops=21561688 p=12 *)
Lemma bsim_2927_00 : halts (TM_from_str "1RB0RD_1LC1LB_1RE1LD_1LA0LC_1RF0RE_1RG0RA_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21561704). vm_cast_no_check (eq_refl (Some true)). Qed.
