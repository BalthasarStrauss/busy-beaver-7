(* BSIM7_3243.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3243) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33648340833 ops=30184530 p=3 *)
Lemma bsim_3243_00 : halts (TM_from_str "1RB1RC_1LC0RA_1RF0RD_1LE0LD_1LC1LB_1RG1RA_0LC---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 30184546). vm_cast_no_check (eq_refl (Some true)). Qed.
