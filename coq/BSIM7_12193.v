(* BSIM7_12193.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12193) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179164989199094 ops=35596522 p=12 *)
Lemma bsim_12193_00 : halts (TM_from_str "1RB1LE_1RC0RB_1LD0RB_1LF0RA_0LC1LG_1LA1RD_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35596538). vm_cast_no_check (eq_refl (Some true)). Qed.
