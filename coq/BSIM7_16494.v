(* BSIM7_16494.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16494) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23456390711881 ops=22019690 p=12 *)
Lemma bsim_16494_00 : halts (TM_from_str "1RB0LF_0RC1RE_1RD0RE_0LC---_1RF0LG_1LA1RG_0RE1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22019706). vm_cast_no_check (eq_refl (Some true)). Qed.
