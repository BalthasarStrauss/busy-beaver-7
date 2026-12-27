(* BSIM7_4648.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4648) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11184514479296 ops=22754236 p=12 *)
Lemma bsim_4648_00 : halts (TM_from_str "1RB1RF_0RC0RD_0LD1LG_0LE1LC_1LA1LE_0RA0RF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22754252). vm_cast_no_check (eq_refl (Some true)). Qed.
