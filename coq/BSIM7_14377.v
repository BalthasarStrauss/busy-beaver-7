(* BSIM7_14377.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14377) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45753610419417 ops=24950583 p=12 *)
Lemma bsim_14377_00 : halts (TM_from_str "1RB0LE_0LC0RC_1LD1RD_1RE1RF_1LA1LE_0RG1LB_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24950599). vm_cast_no_check (eq_refl (Some true)). Qed.
