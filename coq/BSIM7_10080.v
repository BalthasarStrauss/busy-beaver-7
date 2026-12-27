(* BSIM7_10080.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10080) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66237648574 ops=22379501 p=12 *)
Lemma bsim_10080_00 : halts (TM_from_str "1RB1RE_0LC1RA_1LD0RB_0LE0LA_0RA1LF_1LG0RG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22379517). vm_cast_no_check (eq_refl (Some true)). Qed.
