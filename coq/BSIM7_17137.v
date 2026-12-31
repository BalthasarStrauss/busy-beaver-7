(* BSIM7_17137.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17137) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=112275698610878 ops=22525596 p=12 *)
Lemma bsim_17137_00 : halts (TM_from_str "1RB---_1LC0LC_1LD1LC_0LE1LF_0RF1LE_1RG1LA_1LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22525612). vm_cast_no_check (eq_refl (Some true)). Qed.
