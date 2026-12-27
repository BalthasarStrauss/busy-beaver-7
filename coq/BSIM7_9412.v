(* BSIM7_9412.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9412) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=123767664319507 ops=42283261 p=12 *)
Lemma bsim_9412_00 : halts (TM_from_str "1RB0LE_0LC1RF_1RE0RD_1RC1RB_1LA1LE_1RG1RC_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42283277). vm_cast_no_check (eq_refl (Some true)). Qed.
