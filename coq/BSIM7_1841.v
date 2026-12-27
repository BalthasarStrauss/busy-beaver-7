(* BSIM7_1841.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1841) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48080986539331 ops=26804416 p=12 *)
Lemma bsim_1841_00 : halts (TM_from_str "1RB0RC_1LA1RF_1LD1LC_1LE1LG_0RB---_1RB0RB_1LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26804432). vm_cast_no_check (eq_refl (Some true)). Qed.
