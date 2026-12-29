(* BSIM7_377.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 377) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10149297857 ops=694319 p=6 *)
Lemma bsim_377_00 : halts (TM_from_str "1RB1LA_1RC0LD_0LA0RC_0RG1LE_1LF0RG_1LC0LD_---0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 694335). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10149297857 ops=694319 p=6 *)
Lemma bsim_377_01 : halts (TM_from_str "1RB1LA_1RC0LD_0LA0RC_1LG1LE_1LF0RG_1LC0LD_---0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 694335). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10149297857 ops=694319 p=6 *)
Lemma bsim_377_02 : halts (TM_from_str "1RB1LA_1RC0LD_0LA0RC_1RG1LE_1LF0RG_1LC0LD_---0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 694335). vm_cast_no_check (eq_refl (Some true)). Qed.
