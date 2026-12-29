(* BSIM7_14702.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14702) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=139157247110139 ops=24608897 p=8 *)
Lemma bsim_14702_00 : halts (TM_from_str "1RB1LG_1LC0LF_1RG0LD_1LE---_1LA0RB_0RA0RG_1LB1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 24608913). vm_cast_no_check (eq_refl (Some true)). Qed.
