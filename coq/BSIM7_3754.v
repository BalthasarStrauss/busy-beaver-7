(* BSIM7_3754.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3754) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62676871223033 ops=32651203 p=10 *)
Lemma bsim_3754_00 : halts (TM_from_str "1RB---_1RC1RB_1LD0RB_0LA1LE_0RB1LF_1RF1LG_1LF0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32651219). vm_cast_no_check (eq_refl (Some true)). Qed.
