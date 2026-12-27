(* BSIM7_6617.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6617) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118728570071097 ops=36185600 p=12 *)
Lemma bsim_6617_00 : halts (TM_from_str "1RB---_0RC0RB_1LD1LA_0LE1LC_1LF0LF_0LG0LB_1LB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36185616). vm_cast_no_check (eq_refl (Some true)). Qed.
