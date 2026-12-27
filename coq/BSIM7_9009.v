(* BSIM7_9009.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9009) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77778592812077 ops=41348108 p=8 *)
Lemma bsim_9009_00 : halts (TM_from_str "1RB1LC_1LC1RF_1RE1LD_0LC1RA_1LA0RA_1RG0RB_---1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41348124). vm_cast_no_check (eq_refl (Some true)). Qed.
