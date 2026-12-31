(* BSIM7_18166.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18166) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18764485696196 ops=21436582 p=12 *)
Lemma bsim_18166_00 : halts (TM_from_str "1RB0LA_0RC0RE_1LD1RC_0RE0LG_---1RF_1LA0RF_0LC1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21436598). vm_cast_no_check (eq_refl (Some true)). Qed.
