(* BSIM7_7922.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7922) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107557973558949 ops=34103007 p=7 *)
Lemma bsim_7922_00 : halts (TM_from_str "1RB0LF_0LB1RC_0RD1LG_0LE0LC_1LA---_0LC1LE_0RF0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34103023). vm_cast_no_check (eq_refl (Some true)). Qed.
