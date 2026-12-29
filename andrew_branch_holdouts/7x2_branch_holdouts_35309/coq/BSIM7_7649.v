(* BSIM7_7649.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7649) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40108552236 ops=455359296 p=12 *)
Lemma bsim_7649_00 : halts (TM_from_str "1RB0LE_0RC0RG_1RD0LA_1RE1RA_1LC1RF_1RE0RD_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 455359312). vm_cast_no_check (eq_refl (Some true)). Qed.
