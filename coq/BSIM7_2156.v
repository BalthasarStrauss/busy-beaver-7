(* BSIM7_2156.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2156) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11009463943969 ops=30535598 p=8 *)
Lemma bsim_2156_00 : halts (TM_from_str "1RB---_1RC0LA_1RD0RB_1LE0RC_0LF0LD_0LG1LD_1LB1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30535614). vm_cast_no_check (eq_refl (Some true)). Qed.
