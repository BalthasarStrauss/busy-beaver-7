(* BSIM7_14556.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14556) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=181591806681522 ops=25359220 p=12 *)
Lemma bsim_14556_00 : halts (TM_from_str "1RB0LC_0RC0LE_1RD1RG_1LB1RC_0LF1RA_0RA1LA_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25359236). vm_cast_no_check (eq_refl (Some true)). Qed.
