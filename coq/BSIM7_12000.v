(* BSIM7_12000.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12000) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55822348875 ops=28309668 p=12 *)
Lemma bsim_12000_00 : halts (TM_from_str "1RB0RD_1LC0LG_0RD1LB_1RF1LE_0LD1RA_0RA1LE_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28309684). vm_cast_no_check (eq_refl (Some true)). Qed.
