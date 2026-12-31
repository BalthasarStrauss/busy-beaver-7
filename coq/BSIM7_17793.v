(* BSIM7_17793.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17793) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37493125700095 ops=20780012 p=12 *)
Lemma bsim_17793_00 : halts (TM_from_str "1RB1LG_1RC1LB_0LD0RB_1LA0RE_1LF---_0LC0LG_0RG0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20780028). vm_cast_no_check (eq_refl (Some true)). Qed.
