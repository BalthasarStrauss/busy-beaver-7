(* BSIM7_14814.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14814) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138575640495 ops=26004163 p=6 *)
Lemma bsim_14814_00 : halts (TM_from_str "1RB1LE_0RC1LG_1LD0RB_0LE---_0LF0LC_1LA1RF_1RC0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26004179). vm_cast_no_check (eq_refl (Some true)). Qed.
