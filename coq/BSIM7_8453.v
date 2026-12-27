(* BSIM7_8453.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8453) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91782946165912 ops=39899345 p=12 *)
Lemma bsim_8453_00 : halts (TM_from_str "1RB1LA_1RC0RA_1LD0RB_1LF1RE_0LF1LE_0LG0LD_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39899361). vm_cast_no_check (eq_refl (Some true)). Qed.
