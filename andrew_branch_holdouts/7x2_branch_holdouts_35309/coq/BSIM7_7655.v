(* BSIM7_7655.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7655) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2729958169277001 ops=457959076 p=9 *)
Lemma bsim_7655_00 : halts (TM_from_str "1RB---_1LC0LB_0LD1LB_1LE1LA_1RF0RE_1RG0RE_1LC0LB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 457959092). vm_cast_no_check (eq_refl (Some true)). Qed.
