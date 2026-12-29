(* BSIM7_14163.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14163) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31531432468938 ops=24134337 p=12 *)
Lemma bsim_14163_00 : halts (TM_from_str "1RB---_1RC0RG_0LD0LC_1RF1RE_1LC1RF_0RG0RA_1RE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24134353). vm_cast_no_check (eq_refl (Some true)). Qed.
