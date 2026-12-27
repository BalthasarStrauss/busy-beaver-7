(* BSIM7_5665.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5665) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52825261873179 ops=35831813 p=10 *)
Lemma bsim_5665_00 : halts (TM_from_str "1RB0RG_1LC1LB_0RD0LB_0RE1RE_1RF1RA_---1LD_1LE1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 35831829). vm_cast_no_check (eq_refl (Some true)). Qed.
