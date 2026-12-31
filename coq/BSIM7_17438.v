(* BSIM7_17438.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17438) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7947211074427 ops=24450106 p=12 *)
Lemma bsim_17438_00 : halts (TM_from_str "1RB0RB_1LC0RA_1RF0LD_0LE0LD_0LB0RG_1RE1RF_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24450122). vm_cast_no_check (eq_refl (Some true)). Qed.
