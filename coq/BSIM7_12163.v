(* BSIM7_12163.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12163) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158755014378701 ops=31037404 p=12 *)
Lemma bsim_12163_00 : halts (TM_from_str "1RB0RE_1LC1RA_1LD0LD_1LE1LF_0RB0RG_0LC1LE_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31037420). vm_cast_no_check (eq_refl (Some true)). Qed.
