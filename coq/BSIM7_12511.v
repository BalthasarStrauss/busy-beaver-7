(* BSIM7_12511.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12511) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=126432568574511 ops=30203971 p=7 *)
Lemma bsim_12511_00 : halts (TM_from_str "1RB0RF_1LC1RG_1RE0LD_0LB0LD_0LF0RC_---0RA_1RC1LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30203987). vm_cast_no_check (eq_refl (Some true)). Qed.
