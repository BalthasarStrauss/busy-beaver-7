(* BSIM7_1567.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1567) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36051085772126 ops=24265677 p=9 *)
Lemma bsim_1567_00 : halts (TM_from_str "1RB1RE_1LC0LG_0RA0LD_1LB0LB_0RG1RF_0RB---_0RC1LG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24265693). vm_cast_no_check (eq_refl (Some true)). Qed.
