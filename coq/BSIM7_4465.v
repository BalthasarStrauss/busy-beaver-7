(* BSIM7_4465.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4465) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11038924787915 ops=30275297 p=12 *)
Lemma bsim_4465_00 : halts (TM_from_str "1RB1LA_1RC0RC_1RD1RA_0LE1LD_0LF1LE_0RA0LG_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30275313). vm_cast_no_check (eq_refl (Some true)). Qed.
