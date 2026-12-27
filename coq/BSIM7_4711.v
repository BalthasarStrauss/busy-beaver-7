(* BSIM7_4711.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4711) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77071312879590 ops=32368915 p=12 *)
Lemma bsim_4711_00 : halts (TM_from_str "1RB0LF_1RC1RF_0RD0RE_1RE---_1LB1RG_0LA1LF_0RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32368931). vm_cast_no_check (eq_refl (Some true)). Qed.
