(* BSIM7_12453.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12453) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58551959695881 ops=22985573 p=12 *)
Lemma bsim_12453_00 : halts (TM_from_str "1RB0RD_1LC0LE_1LD0LC_1RE0RG_1LD0RF_0RB1RA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22985589). vm_cast_no_check (eq_refl (Some true)). Qed.
