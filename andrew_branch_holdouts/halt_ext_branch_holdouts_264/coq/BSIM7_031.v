(* BSIM7_031.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 31) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65541391267982 ops=30708282 p=8 *)
Lemma bsim_031_00 : halts (TM_from_str "1RB0RF_1LC1LB_1RD0LC_1LE0RE_1RA0RB_---1RG_0RD0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30708298). vm_cast_no_check (eq_refl (Some true)). Qed.
