(* BSIM7_17257.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17257) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47297141014366 ops=24134337 p=12 *)
Lemma bsim_17257_00 : halts (TM_from_str "1RB---_1RC0RG_0LD0LC_1RF1RE_1LC1RF_1LB0RA_1RE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24134353). vm_cast_no_check (eq_refl (Some true)). Qed.
