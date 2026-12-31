(* BSIM7_18546.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18546) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40696635513082 ops=23298342 p=12 *)
Lemma bsim_18546_00 : halts (TM_from_str "1RB0RA_1LC0LG_1RA1LD_1RE1LF_1RD1LE_0LB0LC_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23298358). vm_cast_no_check (eq_refl (Some true)). Qed.
