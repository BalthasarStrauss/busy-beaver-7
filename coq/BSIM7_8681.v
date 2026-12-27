(* BSIM7_8681.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8681) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84782295515 ops=40359921 p=12 *)
Lemma bsim_8681_00 : halts (TM_from_str "1RB1LE_0LC0RG_1RE1LD_0LC1LC_1RF0RB_---0RA_1LB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40359937). vm_cast_no_check (eq_refl (Some true)). Qed.
