(* BSIM7_13829.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13829) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66216468158 ops=22379501 p=12 *)
Lemma bsim_13829_00 : halts (TM_from_str "1RB1RF_1LC1RA_1LG0RD_1LE0LD_0LF0LA_0RA1LC_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379517). vm_cast_no_check (eq_refl (Some true)). Qed.
