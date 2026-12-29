(* BSIM7_14319.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14319) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57852640913130 ops=21017175 p=12 *)
Lemma bsim_14319_00 : halts (TM_from_str "1RB0RA_1LC1RA_1RD1LB_0LE1LD_1RA1LF_1LG1LC_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21017191). vm_cast_no_check (eq_refl (Some true)). Qed.
