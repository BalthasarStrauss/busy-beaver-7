(* BSIM7_3004.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3004) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21343566745811 ops=29850315 p=12 *)
Lemma bsim_3004_00 : halts (TM_from_str "1RB1RE_1RC1LC_1LD0LB_1RE1LC_1RF1RA_---0RG_1RA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29850331). vm_cast_no_check (eq_refl (Some true)). Qed.
