(* BSIM7_14578.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14578) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28953188503086 ops=21056455 p=12 *)
Lemma bsim_14578_00 : halts (TM_from_str "1RB0RF_1RC0RD_0LD0LC_1RF1RE_1LC---_0RA1RG_1RF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21056471). vm_cast_no_check (eq_refl (Some true)). Qed.
