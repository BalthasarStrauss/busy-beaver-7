(* BSIM7_15232.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15232) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51907602584627 ops=23903793 p=4 *)
Lemma bsim_15232_00 : halts (TM_from_str "1RB---_1RC0LF_1RD0LG_1RE0RA_1LE1RF_1LB1LG_1RC1LC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 23903809). vm_cast_no_check (eq_refl (Some true)). Qed.
