(* BSIM7_2370.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2370) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96663762760 ops=32912363 p=12 *)
Lemma bsim_2370_00 : halts (TM_from_str "1RB1LG_1LC1LG_0RG1LD_1LE1LD_1RF0RA_---1RE_0LB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32912379). vm_cast_no_check (eq_refl (Some true)). Qed.
