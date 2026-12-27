(* BSIM7_10708.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10708) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=159909598715034 ops=44875067 p=12 *)
Lemma bsim_10708_00 : halts (TM_from_str "1RB1LG_0RC0RB_1LD1LA_0LE---_1LA1LF_0RF0LD_0LB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44875083). vm_cast_no_check (eq_refl (Some true)). Qed.
