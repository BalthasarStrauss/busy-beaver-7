(* BSIM7_15906.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15906) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49189092227 ops=27669388 p=12 *)
Lemma bsim_15906_00 : halts (TM_from_str "1RB1RB_0LC1RE_1LD1LB_0RB1LC_1RF0RG_---1RA_1RC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27669404). vm_cast_no_check (eq_refl (Some true)). Qed.
