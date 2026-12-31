(* BSIM7_17256.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17256) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31531432468938 ops=24134337 p=12 *)
Lemma bsim_17256_00 : halts (TM_from_str "1RB---_1RC0RG_0LD0LC_1RF1RE_1LC1RF_0RG0RA_1RE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24134353). vm_cast_no_check (eq_refl (Some true)). Qed.
