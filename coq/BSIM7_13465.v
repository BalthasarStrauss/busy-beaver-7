(* BSIM7_13465.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13465) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=219892046650454 ops=42120115 p=12 *)
Lemma bsim_13465_00 : halts (TM_from_str "1RB0LG_1RC1LF_0RD0LD_1LE1RB_1LB0RD_---1LG_0RC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42120131). vm_cast_no_check (eq_refl (Some true)). Qed.
