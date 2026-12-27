(* BSIM7_5267.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5267) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95162687202800 ops=29834646 p=12 *)
Lemma bsim_5267_00 : halts (TM_from_str "1RB1LC_1LB0RC_1LA0RD_1LE1LD_1RF0LD_---0RG_1RC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29834662). vm_cast_no_check (eq_refl (Some true)). Qed.
