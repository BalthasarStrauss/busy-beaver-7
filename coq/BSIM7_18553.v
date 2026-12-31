(* BSIM7_18553.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18553) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106920318540565 ops=23493312 p=12 *)
Lemma bsim_18553_00 : halts (TM_from_str "1RB---_0RC0LC_0RD0LA_1LE0RC_0LF0LG_1RD0LB_1RC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23493328). vm_cast_no_check (eq_refl (Some true)). Qed.
