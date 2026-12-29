(* BSIM7_14013.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14013) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23475714494162 ops=23417342 p=12 *)
Lemma bsim_14013_00 : halts (TM_from_str "1RB1LD_0RC0RB_1LD0RF_1LE1LA_0LG0LA_---1LA_1RD0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23417358). vm_cast_no_check (eq_refl (Some true)). Qed.
