(* BSIM7_3675.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3675) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56085076602 ops=23440858 p=12 *)
Lemma bsim_3675_00 : halts (TM_from_str "1RB0LF_1RC0RC_0RD1RA_1LE0LA_0LA0LG_1LE1LA_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23440874). vm_cast_no_check (eq_refl (Some true)). Qed.
