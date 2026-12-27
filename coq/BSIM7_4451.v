(* BSIM7_4451.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4451) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=183285261707 ops=27543745 p=8 *)
Lemma bsim_4451_00 : halts (TM_from_str "1RB1LF_1RC0LE_1LD0LC_1RE0LC_1RG0RF_0RB0RE_1RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27543761). vm_cast_no_check (eq_refl (Some true)). Qed.
