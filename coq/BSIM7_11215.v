(* BSIM7_11215.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11215) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118013381614491 ops=46580531 p=12 *)
Lemma bsim_11215_00 : halts (TM_from_str "1RB0LF_0LC1LE_0RA0LD_1LB0RG_1LA1RF_1LD0RF_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46580547). vm_cast_no_check (eq_refl (Some true)). Qed.
