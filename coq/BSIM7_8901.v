(* BSIM7_8901.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8901) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6127697712948 ops=40984073 p=7 *)
Lemma bsim_8901_00 : halts (TM_from_str "1RB---_0LC0RB_0LG1LD_0RE1LB_1LA0LF_1RD0LC_0RF1LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 40984089). vm_cast_no_check (eq_refl (Some true)). Qed.
