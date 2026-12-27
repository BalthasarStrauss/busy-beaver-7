(* BSIM7_8415.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8415) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71498208439508 ops=39646437 p=10 *)
Lemma bsim_8415_00 : halts (TM_from_str "1RB---_1RC1LG_1LD0RF_1LE0LD_1LB0LD_0RC0RB_0LA1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39646453). vm_cast_no_check (eq_refl (Some true)). Qed.
