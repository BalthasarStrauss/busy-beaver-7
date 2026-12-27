(* BSIM7_9684.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9684) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=125987413923 ops=32923824 p=12 *)
Lemma bsim_9684_00 : halts (TM_from_str "1RB1LA_1LC0RA_1LE1RD_1LG0RC_0LF1LC_1RF0RB_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32923840). vm_cast_no_check (eq_refl (Some true)). Qed.
