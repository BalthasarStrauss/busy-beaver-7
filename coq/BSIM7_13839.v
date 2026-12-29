(* BSIM7_13839.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13839) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7553137164624 ops=22513746 p=12 *)
Lemma bsim_13839_00 : halts (TM_from_str "1RB0LC_1LC0LD_1RF1LD_1LE1LB_1RF1RA_0RG1RE_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22513762). vm_cast_no_check (eq_refl (Some true)). Qed.
