(* BSIM7_14621.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14621) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117635166035615 ops=25493625 p=12 *)
Lemma bsim_14621_00 : halts (TM_from_str "1RB---_1RC1LF_1RD0RB_1RE1LG_1LB0RD_1RF0LD_0LE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25493641). vm_cast_no_check (eq_refl (Some true)). Qed.
