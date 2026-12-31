(* BSIM7_17354.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17354) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57228013365904 ops=24126586 p=12 *)
Lemma bsim_17354_00 : halts (TM_from_str "1RB---_1LC0RB_1LD1LA_1LE1LC_0LG1RF_1RC0LF_0RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24126602). vm_cast_no_check (eq_refl (Some true)). Qed.
