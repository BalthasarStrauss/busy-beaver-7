(* BSIM7_2289.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2289) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=697496414 ops=13024593 p=12 *)
Lemma bsim_2289_00 : ~ halts (TM_from_str "1RB1RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RA1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 13024609). vm_cast_no_check (eq_refl (Some false)). Qed.
