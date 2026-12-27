(* BSIM7_3521.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3521) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=187785164225326 ops=27626336 p=12 *)
Lemma bsim_3521_00 : halts (TM_from_str "1RB0LA_1RC---_0RD0RG_1LE1LD_1LA0RF_1LG1RE_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27626352). vm_cast_no_check (eq_refl (Some true)). Qed.
