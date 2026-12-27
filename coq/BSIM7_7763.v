(* BSIM7_7763.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7763) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35798116468539 ops=30058911 p=12 *)
Lemma bsim_7763_00 : halts (TM_from_str "1RB1LG_0LB0RC_1LD0RF_1LE0LG_1LA0LA_0RC1RC_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30058927). vm_cast_no_check (eq_refl (Some true)). Qed.
