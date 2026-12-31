(* BSIM7_16912.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16912) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53224745872 ops=21211790 p=12 *)
Lemma bsim_16912_00 : halts (TM_from_str "1RB1RC_0LC1RA_0LF1LD_0LE0LA_0RA1LG_---1RE_1LC0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21211806). vm_cast_no_check (eq_refl (Some true)). Qed.
