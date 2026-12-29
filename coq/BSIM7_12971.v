(* BSIM7_12971.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12971) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11184506287442 ops=22754236 p=12 *)
Lemma bsim_12971_00 : halts (TM_from_str "1RB1RF_0LC0RD_1LA1LC_0LC1LE_0LD1LG_0RA0RF_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22754252). vm_cast_no_check (eq_refl (Some true)). Qed.
