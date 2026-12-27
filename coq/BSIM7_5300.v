(* BSIM7_5300.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5300) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=185542836228062 ops=33550410 p=12 *)
Lemma bsim_5300_00 : halts (TM_from_str "1RB1LD_1RC---_1LA1RC_1RE0LE_1LF1RG_1RE0LC_1LF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33550426). vm_cast_no_check (eq_refl (Some true)). Qed.
