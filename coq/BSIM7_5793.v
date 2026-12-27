(* BSIM7_5793.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5793) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51085257250129 ops=29092443 p=12 *)
Lemma bsim_5793_00 : halts (TM_from_str "1RB1LF_0RC1RC_1LD0RB_1LE1LF_1RC0LD_1LG---_0LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29092459). vm_cast_no_check (eq_refl (Some true)). Qed.
