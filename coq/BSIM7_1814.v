(* BSIM7_1814.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1814) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46417431927 ops=26497677 p=12 *)
Lemma bsim_1814_00 : halts (TM_from_str "1RB1RF_0LC0RD_1RC1LB_---1RE_0RA1RE_1LG0LE_1LC1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26497693). vm_cast_no_check (eq_refl (Some true)). Qed.
