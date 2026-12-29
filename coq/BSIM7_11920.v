(* BSIM7_11920.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11920) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77610091804327 ops=35256516 p=10 *)
Lemma bsim_11920_00 : halts (TM_from_str "1RB0RA_1LC1RF_0LD0LC_1RE1RB_1RF---_0RG1RE_1RA0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35256532). vm_cast_no_check (eq_refl (Some true)). Qed.
