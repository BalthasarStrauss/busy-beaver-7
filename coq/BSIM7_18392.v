(* BSIM7_18392.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18392) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84999230414761 ops=23095759 p=10 *)
Lemma bsim_18392_00 : halts (TM_from_str "1RB0LA_0RC---_1LC1RD_0RE1LA_1RF0RG_1RC1RA_0LF1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23095775). vm_cast_no_check (eq_refl (Some true)). Qed.
