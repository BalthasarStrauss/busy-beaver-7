(* BSIM7_6724.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6724) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54861487918379 ops=28839353 p=12 *)
Lemma bsim_6724_00 : halts (TM_from_str "1RB0LC_1RC0RG_1LD0RE_1RF0LC_1LC---_1LF0RA_0RD1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28839369). vm_cast_no_check (eq_refl (Some true)). Qed.
