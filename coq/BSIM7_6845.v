(* BSIM7_6845.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6845) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15553826721953 ops=26221811 p=12 *)
Lemma bsim_6845_00 : halts (TM_from_str "1RB0RD_0LC1LE_1LD1LB_1RA1RE_1RF1LC_---1RG_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26221827). vm_cast_no_check (eq_refl (Some true)). Qed.
