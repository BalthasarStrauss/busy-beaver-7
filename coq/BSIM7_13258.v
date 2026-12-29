(* BSIM7_13258.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13258) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61600438312012 ops=39280973 p=12 *)
Lemma bsim_13258_00 : halts (TM_from_str "1RB1RG_0RC1LE_0LD---_1RE1RD_1RF0RA_1LG1LF_0RD0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39280989). vm_cast_no_check (eq_refl (Some true)). Qed.
