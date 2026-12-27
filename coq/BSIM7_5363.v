(* BSIM7_5363.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5363) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64812833479 ops=22072595 p=12 *)
Lemma bsim_5363_00 : halts (TM_from_str "1RB1RD_1RC1LE_1LC1LD_1RE0LB_0LB1RF_1RG0RA_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22072611). vm_cast_no_check (eq_refl (Some true)). Qed.
