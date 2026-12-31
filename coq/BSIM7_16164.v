(* BSIM7_16164.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16164) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=157186219031477 ops=20306528 p=12 *)
Lemma bsim_16164_00 : halts (TM_from_str "1RB0LD_0LC1RD_0RA1LC_1LE1LG_1LF1LE_0LC1LA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
