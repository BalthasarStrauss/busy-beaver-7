(* BSIM7_2211.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2211) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=314244251499801 ops=31147887 p=12 *)
Lemma bsim_2211_00 : halts (TM_from_str "1RB---_1RC1RC_1RD0LC_0RE0RA_0RF0LA_1LF0LG_0RB0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31147903). vm_cast_no_check (eq_refl (Some true)). Qed.
