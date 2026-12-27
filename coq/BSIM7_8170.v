(* BSIM7_8170.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8170) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=162862520214 ops=37601814 p=12 *)
Lemma bsim_8170_00 : halts (TM_from_str "1RB1LE_0RC1RE_1RD1LG_1LE0RA_1RF0LD_---1LC_1LC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37601830). vm_cast_no_check (eq_refl (Some true)). Qed.
