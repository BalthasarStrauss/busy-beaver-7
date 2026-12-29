(* BSIM7_12523.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12523) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=73850598558 ops=31721408 p=12 *)
Lemma bsim_12523_00 : halts (TM_from_str "1RB0RB_0LC0RC_1RF0LD_1LE---_1LC1LG_0RG1RE_1LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31721424). vm_cast_no_check (eq_refl (Some true)). Qed.
