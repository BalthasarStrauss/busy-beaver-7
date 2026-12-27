(* BSIM7_9408.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9408) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=286171176341147 ops=42276935 p=12 *)
Lemma bsim_9408_00 : halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RE1RF_1RA0RG_1LC0LB_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42276951). vm_cast_no_check (eq_refl (Some true)). Qed.
