(* BSIM7_11456.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11456) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62833228581993 ops=47442812 p=8 *)
Lemma bsim_11456_00 : halts (TM_from_str "1RB0RE_1RC0LB_0RD0RA_1RE---_0RF1LG_1LG1RA_1LA1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 47442828). vm_cast_no_check (eq_refl (Some true)). Qed.
