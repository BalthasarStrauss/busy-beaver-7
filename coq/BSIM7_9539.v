(* BSIM7_9539.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9539) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429236688934 ops=42645273 p=12 *)
Lemma bsim_9539_00 : halts (TM_from_str "1RB1RC_1LA1RF_1RF0LD_---1LE_1LA0LE_1RG0RB_1LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42645289). vm_cast_no_check (eq_refl (Some true)). Qed.
