(* BSIM7_12509.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12509) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3905923458509 ops=30104520 p=6 *)
Lemma bsim_12509_00 : halts (TM_from_str "1RB1RF_1RC0RE_1LD---_1LE1LD_1RA0RG_0LB1RA_0RF0LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 30104536). vm_cast_no_check (eq_refl (Some true)). Qed.
