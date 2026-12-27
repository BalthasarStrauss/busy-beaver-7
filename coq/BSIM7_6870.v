(* BSIM7_6870.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6870) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1612160119123 ops=29686617 p=12 *)
Lemma bsim_6870_00 : halts (TM_from_str "1RB0RD_1RC1RE_1LD0LE_1RA0LC_0RF1LC_1LB1RG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29686633). vm_cast_no_check (eq_refl (Some true)). Qed.
