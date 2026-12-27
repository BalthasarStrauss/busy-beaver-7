(* BSIM7_6165.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6165) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109198803594 ops=31264428 p=8 *)
Lemma bsim_6165_00 : halts (TM_from_str "1RB1LF_1RC0RG_0RD1RB_1RE---_1LF0RC_0LA1LE_1LE1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31264444). vm_cast_no_check (eq_refl (Some true)). Qed.
