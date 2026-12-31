(* BSIM7_16429.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16429) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85279025542 ops=21815817 p=12 *)
Lemma bsim_16429_00 : halts (TM_from_str "1RB0LB_1RC0LE_1LD1RC_1RF1LA_0LG0LF_0RC0RB_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21815833). vm_cast_no_check (eq_refl (Some true)). Qed.
