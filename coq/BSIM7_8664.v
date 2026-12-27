(* BSIM7_8664.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8664) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=292917137732 ops=40312636 p=10 *)
Lemma bsim_8664_00 : halts (TM_from_str "1RB1LC_1LA0RD_1LD0LF_1LE1RG_1RF---_1LG1LB_1RB1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40312652). vm_cast_no_check (eq_refl (Some true)). Qed.
