(* BSIM7_11143.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11143) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91782935924100 ops=39899345 p=12 *)
Lemma bsim_11143_00 : halts (TM_from_str "1RB1LA_1RC0RA_1LD0RB_0LE1LD_0LF0LG_1LA---_1LE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39899361). vm_cast_no_check (eq_refl (Some true)). Qed.
