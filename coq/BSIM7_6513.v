(* BSIM7_6513.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6513) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75827117344195 ops=23689071 p=7 *)
Lemma bsim_6513_00 : halts (TM_from_str "1RB0RA_1RC1RF_1RD1LB_1RE---_0LC0RA_1RG1LF_1LE0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23689087). vm_cast_no_check (eq_refl (Some true)). Qed.
