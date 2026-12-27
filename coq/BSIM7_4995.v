(* BSIM7_4995.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4995) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4468572975426 ops=23570710 p=12 *)
Lemma bsim_4995_00 : halts (TM_from_str "1RB---_1LB0RC_1LD0LC_1LA1LE_0LF0RG_1RG1LB_1RE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23570726). vm_cast_no_check (eq_refl (Some true)). Qed.
