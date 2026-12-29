(* BSIM7_12471.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12471) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=110644268385145 ops=25911128 p=12 *)
Lemma bsim_12471_00 : halts (TM_from_str "1RB0LE_1LC1RC_1LD0RB_0LA1LA_0RC1LF_1LG1RC_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25911144). vm_cast_no_check (eq_refl (Some true)). Qed.
