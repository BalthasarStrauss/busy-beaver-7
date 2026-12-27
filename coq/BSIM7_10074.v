(* BSIM7_10074.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10074) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5045450457635 ops=22048136 p=12 *)
Lemma bsim_10074_00 : halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1LE1LB_1RC1RE_1LF0RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22048152). vm_cast_no_check (eq_refl (Some true)). Qed.
