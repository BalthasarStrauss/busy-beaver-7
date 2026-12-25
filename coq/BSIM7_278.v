(* BSIM7_278.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 278) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103534160312 ops=35905500 p=9 *)
Lemma bsim_278_00 : halts (TM_from_str "1RB0LC_1RC0RF_0LA1LD_1LE1RF_1LA---_0RA0RG_1LA1RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 35905516). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=796029035832334 ops=53876469 p=10 *)
Lemma bsim_278_01 : halts (TM_from_str "1RB1RF_0RC1RE_1RD0RA_0RE0RA_1LA---_1LG1LD_0LA0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 53876485). vm_cast_no_check (eq_refl (Some true)). Qed.
