(* BSIM7_6509.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6509) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=613026128798 ops=150892489 p=6 *)
Lemma bsim_6509_00 : halts (TM_from_str "1RB---_0RC1LE_1RD1LF_0LB0RD_0LF0LA_1LC0LG_1LF1LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 150892505). vm_cast_no_check (eq_refl (Some true)). Qed.
