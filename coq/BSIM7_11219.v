(* BSIM7_11219.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11219) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=257546976207 ops=46591324 p=12 *)
Lemma bsim_11219_00 : halts (TM_from_str "1RB0LE_1RC1RB_1RD1RF_1LA1LF_---0LC_1LD0LG_1RF0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46591340). vm_cast_no_check (eq_refl (Some true)). Qed.
