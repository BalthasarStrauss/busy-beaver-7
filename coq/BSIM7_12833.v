(* BSIM7_12833.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12833) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65611116123761 ops=27924851 p=12 *)
Lemma bsim_12833_00 : halts (TM_from_str "1RB---_1RC1LG_1RD0LF_1RE1RD_1RF0LC_1LC0RA_0LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27924867). vm_cast_no_check (eq_refl (Some true)). Qed.
