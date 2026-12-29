(* BSIM7_12125.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12125) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42363913197861 ops=25216847 p=12 *)
Lemma bsim_12125_00 : halts (TM_from_str "1RB---_1LC0RC_0RF0RD_1LG1RE_0LE1LF_0LG1RG_1RA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25216863). vm_cast_no_check (eq_refl (Some true)). Qed.
