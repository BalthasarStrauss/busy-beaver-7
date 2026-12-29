(* BSIM7_14301.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14301) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23860829298404 ops=24878818 p=12 *)
Lemma bsim_14301_00 : halts (TM_from_str "1RB1RG_1RC0RA_0RD0LF_1LE1RB_1LC1RB_0LC0LE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24878834). vm_cast_no_check (eq_refl (Some true)). Qed.
