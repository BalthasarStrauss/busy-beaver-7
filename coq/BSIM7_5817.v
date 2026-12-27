(* BSIM7_5817.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5817) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=241469295667001 ops=31911613 p=12 *)
Lemma bsim_5817_00 : halts (TM_from_str "1RB---_0RC1LC_1LD1RE_0LC1RD_1LF0RG_1RA0LF_1RF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31911629). vm_cast_no_check (eq_refl (Some true)). Qed.
