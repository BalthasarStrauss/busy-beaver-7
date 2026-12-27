(* BSIM7_7082.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7082) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104790807215813 ops=20306528 p=12 *)
Lemma bsim_7082_00 : halts (TM_from_str "1RB0LC_1LC0RB_1LF1RD_---0LE_0RA1LE_1LG1LF_0LE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
