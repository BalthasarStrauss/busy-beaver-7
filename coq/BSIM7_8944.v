(* BSIM7_8944.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8944) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=158263269666723 ops=41141511 p=12 *)
Lemma bsim_8944_00 : halts (TM_from_str "1RB1LF_1RC1RD_1LB0RE_0RG0RC_1LF1RA_1LA0LA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41141527). vm_cast_no_check (eq_refl (Some true)). Qed.
