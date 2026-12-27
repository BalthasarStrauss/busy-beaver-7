(* BSIM7_8601.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8601) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35745012126568 ops=30774267 p=12 *)
Lemma bsim_8601_00 : halts (TM_from_str "1RB1LB_0LC0RF_0LE1LD_1LC0LA_1LF---_1RG1RF_1RA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30774283). vm_cast_no_check (eq_refl (Some true)). Qed.
