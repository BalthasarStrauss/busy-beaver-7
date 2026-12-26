(* BSIM7_1637.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1637) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35184430810945 ops=21648086 p=10 *)
Lemma bsim_1637_00 : halts (TM_from_str "1RB1LE_0LC1RF_1RD1RC_1LA0RC_1LG1LA_0RC1RG_---0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21648102). vm_cast_no_check (eq_refl (Some true)). Qed.
