(* BSIM7_18664.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18664) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43176979382 ops=21075990 p=12 *)
Lemma bsim_18664_00 : halts (TM_from_str "1RB1LD_0RC1RE_1LC0LA_1RB1LD_1RB0RF_1RG0RC_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21076006). vm_cast_no_check (eq_refl (Some true)). Qed.
