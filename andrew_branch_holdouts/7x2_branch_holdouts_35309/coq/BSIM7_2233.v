(* BSIM7_2233.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2233) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20332193761 ops=11470721 p=10 *)
Lemma bsim_2233_00 : halts (TM_from_str "1RB1RF_1RC0RB_0RD1LF_0LE1RG_1LC---_1RA0LC_0RB0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 11470737). vm_cast_no_check (eq_refl (Some true)). Qed.
