(* BSIM7_8482.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8482) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149671245254666 ops=40097046 p=10 *)
Lemma bsim_8482_00 : halts (TM_from_str "1RB1RE_0LC---_1LA0RD_1RC0LE_1LD1RF_1LG1RG_1RA0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40097062). vm_cast_no_check (eq_refl (Some true)). Qed.
