(* BSIM7_13548.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13548) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96631363030 ops=27156767 p=12 *)
Lemma bsim_13548_00 : halts (TM_from_str "1RB1LC_1LA0RC_0RD1LF_0LE0LB_1RA---_1LC0RG_1RE1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27156783). vm_cast_no_check (eq_refl (Some true)). Qed.
