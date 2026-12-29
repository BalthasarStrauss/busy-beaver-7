(* BSIM7_1084.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1084) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179016288934 ops=2184751 p=12 *)
Lemma bsim_1084_00 : halts (TM_from_str "1RB1RA_1RC1RG_0LD0RD_1RG1LE_1LC0LF_1LA---_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2184767). vm_cast_no_check (eq_refl (Some true)). Qed.
