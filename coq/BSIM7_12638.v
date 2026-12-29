(* BSIM7_12638.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12638) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51090748658 ops=23203542 p=12 *)
Lemma bsim_12638_00 : halts (TM_from_str "1RB1RA_1RC1RG_0LD1LE_---1LC_1RA1LF_1RD1RG_0RE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23203558). vm_cast_no_check (eq_refl (Some true)). Qed.
