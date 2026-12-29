(* BSIM7_11744.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11744) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=255334887039349 ops=26290877 p=10 *)
Lemma bsim_11744_00 : halts (TM_from_str "1RB1LG_1RC0RB_1LD0LE_1RF1LC_1LA0RE_0LA0LF_1RC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26290893). vm_cast_no_check (eq_refl (Some true)). Qed.
