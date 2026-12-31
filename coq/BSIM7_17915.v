(* BSIM7_17915.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17915) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57094073596 ops=22411326 p=12 *)
Lemma bsim_17915_00 : halts (TM_from_str "1RB0LE_1RC0RE_1RD1LC_1LA1RF_0LA1LA_0RG1LG_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22411342). vm_cast_no_check (eq_refl (Some true)). Qed.
