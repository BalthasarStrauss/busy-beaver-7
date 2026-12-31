(* BSIM7_16468.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16468) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58857640583 ops=21081514 p=12 *)
Lemma bsim_16468_00 : halts (TM_from_str "1RB0RD_1RC1RE_0LD---_1LD0LE_1RF1LE_1LG0RG_1LC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21081530). vm_cast_no_check (eq_refl (Some true)). Qed.
