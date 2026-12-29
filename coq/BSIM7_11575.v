(* BSIM7_11575.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11575) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15565945358101 ops=31732757 p=6 *)
Lemma bsim_11575_00 : halts (TM_from_str "1RB0RG_1RC---_1LD0LA_1RE0LD_1RF0RF_0LA1RA_1LG1LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 31732773). vm_cast_no_check (eq_refl (Some true)). Qed.
