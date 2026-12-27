(* BSIM7_11423.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11423) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25213317950952 ops=47304930 p=12 *)
Lemma bsim_11423_00 : halts (TM_from_str "1RB0RG_1LC0RE_0RD0LC_0LE1LA_0RF1RA_1LB---_0LD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47304946). vm_cast_no_check (eq_refl (Some true)). Qed.
