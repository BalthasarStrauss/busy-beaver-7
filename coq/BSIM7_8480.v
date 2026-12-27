(* BSIM7_8480.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8480) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=149671245254657 ops=40097032 p=10 *)
Lemma bsim_8480_00 : halts (TM_from_str "1RB---_1LC0RA_0RA1RD_1LG1RE_1LF1RF_1RC0LG_1RB0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40097048). vm_cast_no_check (eq_refl (Some true)). Qed.
