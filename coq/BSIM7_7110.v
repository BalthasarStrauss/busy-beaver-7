(* BSIM7_7110.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7110) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5332739034549 ops=23471913 p=12 *)
Lemma bsim_7110_00 : halts (TM_from_str "1RB0LB_1LC0LA_1RD1LB_1RG0RE_1RC0RF_1RA1RE_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23471929). vm_cast_no_check (eq_refl (Some true)). Qed.
