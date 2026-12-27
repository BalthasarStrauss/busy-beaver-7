(* BSIM7_5436.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5436) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11129147232704 ops=31364123 p=12 *)
Lemma bsim_5436_00 : halts (TM_from_str "1RB0LE_0RC1LG_1LD1RB_1LA---_1RF0LB_1RE0LC_0LF1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31364139). vm_cast_no_check (eq_refl (Some true)). Qed.
