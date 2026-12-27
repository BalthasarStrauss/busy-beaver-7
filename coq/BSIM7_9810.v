(* BSIM7_9810.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9810) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105353572611 ops=43007873 p=12 *)
Lemma bsim_9810_00 : halts (TM_from_str "1RB1RA_1LC0RE_---1LD_1RA0LB_0RF1RG_1LF0LD_0LC1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43007889). vm_cast_no_check (eq_refl (Some true)). Qed.
