(* BSIM7_4898.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4898) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29875632754234 ops=24217357 p=7 *)
Lemma bsim_4898_00 : halts (TM_from_str "1RB0LA_1LB0RC_1RD0LD_1LA1RE_1RF---_0RG1RF_0RD1LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24217373). vm_cast_no_check (eq_refl (Some true)). Qed.
