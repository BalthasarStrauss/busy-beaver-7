(* BSIM7_1766.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1766) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=208351247707 ops=4649256 p=6 *)
Lemma bsim_1766_00 : halts (TM_from_str "1RB0RG_1RC0LF_1RD0RB_0RE0LE_1RF0RA_1LB0LF_1LD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 4649272). vm_cast_no_check (eq_refl (Some true)). Qed.
