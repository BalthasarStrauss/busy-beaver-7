(* BSIM7_6379.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6379) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=127498994774 ops=20819937 p=6 *)
Lemma bsim_6379_00 : halts (TM_from_str "1RB---_0LC0RB_1LE0RD_1LB1LA_1LF0LG_1RG1LD_1RB0RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 20819953). vm_cast_no_check (eq_refl (Some true)). Qed.
