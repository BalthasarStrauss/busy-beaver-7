(* BSIM7_16882.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16882) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13982163954392 ops=23259999 p=12 *)
Lemma bsim_16882_00 : halts (TM_from_str "1RB0LC_1RC1RF_1LD1RD_1LA1LE_0LG0RB_1RB0RB_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23260015). vm_cast_no_check (eq_refl (Some true)). Qed.
