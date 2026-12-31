(* BSIM7_18615.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18615) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66012590730 ops=23915447 p=12 *)
Lemma bsim_18615_00 : halts (TM_from_str "1RB1RE_1RC1RF_1LD1RE_---0LC_0RB1RA_1LG0LA_1LA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23915463). vm_cast_no_check (eq_refl (Some true)). Qed.
