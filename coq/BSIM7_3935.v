(* BSIM7_3935.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3935) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53343167157009 ops=24506563 p=12 *)
Lemma bsim_3935_00 : halts (TM_from_str "1RB1RA_0LC1RF_0LF1LD_0LE1LB_0RB0LG_1LA0RA_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24506579). vm_cast_no_check (eq_refl (Some true)). Qed.
