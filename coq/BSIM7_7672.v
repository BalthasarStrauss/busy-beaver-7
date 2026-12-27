(* BSIM7_7672.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7672) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=69463188995005 ops=27502766 p=12 *)
Lemma bsim_7672_00 : halts (TM_from_str "1RB0RD_1RC0RG_1LD1RE_1RF0LC_0LD---_0RG1RD_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27502782). vm_cast_no_check (eq_refl (Some true)). Qed.
