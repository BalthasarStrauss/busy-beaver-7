(* BSIM7_10501.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10501) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40077341535 ops=44716423 p=4 *)
Lemma bsim_10501_00 : halts (TM_from_str "1RB0LE_1RC0RG_0LD1LD_1RA1LC_1LA1RF_0RA---_0RC1RE") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 44716439). vm_cast_no_check (eq_refl (Some true)). Qed.
