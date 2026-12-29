(* BSIM7_7908.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7908) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5364831853471148 ops=861931499 p=5 *)
Lemma bsim_7908_00 : halts (TM_from_str "1RB---_1RC0LC_1LD1RE_1LB0LD_0RC0RF_0LA0RG_0RE0RA") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 861931515). vm_cast_no_check (eq_refl (Some true)). Qed.
