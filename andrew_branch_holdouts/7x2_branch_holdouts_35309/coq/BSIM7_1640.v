(* BSIM7_1640.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1640) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=936428386530 ops=3884119 p=12 *)
Lemma bsim_1640_00 : halts (TM_from_str "1RB0RF_1RC1RA_0RD0LG_1RE0RC_1LF1LE_1LB0LE_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 3884135). vm_cast_no_check (eq_refl (Some true)). Qed.
