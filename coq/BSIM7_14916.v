(* BSIM7_14916.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14916) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36110684123 ops=26151919 p=12 *)
Lemma bsim_14916_00 : halts (TM_from_str "1RB1LF_1LC1RA_---0LD_1LE0RG_1LA1LD_0RG1RF_0LB1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26151935). vm_cast_no_check (eq_refl (Some true)). Qed.
