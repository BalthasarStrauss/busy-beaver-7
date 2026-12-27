(* BSIM7_7291.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7291) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6144053282451 ops=30340661 p=12 *)
Lemma bsim_7291_00 : halts (TM_from_str "1RB0RA_1LC0RE_0LD0LB_1RE1RG_1RF1RG_0LF0RA_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30340677). vm_cast_no_check (eq_refl (Some true)). Qed.
