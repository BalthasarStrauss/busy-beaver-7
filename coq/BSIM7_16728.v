(* BSIM7_16728.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16728) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2772070979148 ops=21141839 p=7 *)
Lemma bsim_16728_00 : halts (TM_from_str "1RB1LF_1LC1RG_1RD0LD_1RC0LE_---1LA_0LC1LA_1RA0RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21141855). vm_cast_no_check (eq_refl (Some true)). Qed.
