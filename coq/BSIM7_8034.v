(* BSIM7_8034.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8034) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32726541724169 ops=27313917 p=12 *)
Lemma bsim_8034_00 : halts (TM_from_str "1RB1RA_0RC1RA_1RD1RG_0LE1RF_1LB1LF_1LE0LF_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27313933). vm_cast_no_check (eq_refl (Some true)). Qed.
