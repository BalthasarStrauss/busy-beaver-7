(* BSIM7_15073.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15073) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=473013383042 ops=25898305 p=8 *)
Lemma bsim_15073_00 : halts (TM_from_str "1RB0RG_1RC0RD_1LD---_1RF0RE_1RA0LF_1LE1LF_1RD0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 25898321). vm_cast_no_check (eq_refl (Some true)). Qed.
