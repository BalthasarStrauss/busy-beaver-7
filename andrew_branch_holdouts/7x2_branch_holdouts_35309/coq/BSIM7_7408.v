(* BSIM7_7408.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7408) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27436655919 ops=311608070 p=12 *)
Lemma bsim_7408_00 : halts (TM_from_str "1RB0LD_1RC1RD_1LA1RF_1RE0LC_0RA1RG_1RC0RB_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 311608086). vm_cast_no_check (eq_refl (Some true)). Qed.
