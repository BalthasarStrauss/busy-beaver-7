(* BSIM7_10113.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10113) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=193513597707513 ops=28311933 p=7 *)
Lemma bsim_10113_00 : halts (TM_from_str "1RB0RE_0RC0LC_1RD---_1LE0LB_1RF0LD_0RG0RF_1RA0LE") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 28311949). vm_cast_no_check (eq_refl (Some true)). Qed.
