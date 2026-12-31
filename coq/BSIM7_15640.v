(* BSIM7_15640.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15640) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=246291068806049 ops=26983670 p=10 *)
Lemma bsim_15640_00 : halts (TM_from_str "1RB1LG_1LC0RA_1LE1RD_0RC0RB_1RA0LF_0LC---_1LD0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26983686). vm_cast_no_check (eq_refl (Some true)). Qed.
