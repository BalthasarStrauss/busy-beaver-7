(* BSIM7_12514.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12514) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103405923693 ops=30454815 p=12 *)
Lemma bsim_12514_00 : halts (TM_from_str "1RB0RG_1LC1RA_0LF1LD_1RE1LC_---0RF_0RD1LA_1RB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30454831). vm_cast_no_check (eq_refl (Some true)). Qed.
