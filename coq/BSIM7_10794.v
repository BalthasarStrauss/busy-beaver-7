(* BSIM7_10794.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10794) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119163781262 ops=45299325 p=12 *)
Lemma bsim_10794_00 : halts (TM_from_str "1RB1LA_1RC0LE_1LD0LD_---1RA_1RF1LB_1RG0RD_1LE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45299341). vm_cast_no_check (eq_refl (Some true)). Qed.
