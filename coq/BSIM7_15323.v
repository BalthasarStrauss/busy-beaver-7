(* BSIM7_15323.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15323) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31531442720966 ops=24134337 p=12 *)
Lemma bsim_15323_00 : halts (TM_from_str "1RB---_1RC0LE_0LD0LC_1RF1RE_1LC1RF_0RG0RA_1RE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24134353). vm_cast_no_check (eq_refl (Some true)). Qed.
