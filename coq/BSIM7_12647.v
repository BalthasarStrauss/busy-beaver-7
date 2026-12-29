(* BSIM7_12647.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12647) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136017641051 ops=24289406 p=12 *)
Lemma bsim_12647_00 : halts (TM_from_str "1RB0LF_0RC1RA_1LD1RB_1LE1RF_0LA1LE_0RE1LG_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24289422). vm_cast_no_check (eq_refl (Some true)). Qed.
