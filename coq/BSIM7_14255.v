(* BSIM7_14255.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14255) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26603070297068 ops=23836286 p=12 *)
Lemma bsim_14255_00 : halts (TM_from_str "1RB0RF_0RC1RA_1LD0LF_0LE0LD_1RA1LD_1RF0RG_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23836302). vm_cast_no_check (eq_refl (Some true)). Qed.
