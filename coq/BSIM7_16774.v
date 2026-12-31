(* BSIM7_16774.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16774) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27951996741 ops=23029607 p=12 *)
Lemma bsim_16774_00 : halts (TM_from_str "1RB1LC_0RC1LE_1RD0LA_1LB1RC_0LA1LF_---1LG_1LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23029623). vm_cast_no_check (eq_refl (Some true)). Qed.
