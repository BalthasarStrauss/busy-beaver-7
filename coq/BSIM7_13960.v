(* BSIM7_13960.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13960) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29155557648 ops=21092913 p=12 *)
Lemma bsim_13960_00 : halts (TM_from_str "1RB0LE_0RC1RC_1RD0RE_1LA0LB_1RF1LE_0RG0RD_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21092929). vm_cast_no_check (eq_refl (Some true)). Qed.
