(* BSIM7_10183.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10183) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68768062969592 ops=39447638 p=10 *)
Lemma bsim_10183_00 : halts (TM_from_str "1RB0RG_1RC1LF_1LD1RE_0LE0LD_1RF1RB_0RA0LA_1RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 39447654). vm_cast_no_check (eq_refl (Some true)). Qed.
