(* BSIM7_5283.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5283) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73635652397 ops=31974378 p=12 *)
Lemma bsim_5283_00 : halts (TM_from_str "1RB1RG_1RC1LD_1LD0RB_0LE1LB_1LF1LG_1RC---_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31974394). vm_cast_no_check (eq_refl (Some true)). Qed.
