(* BSIM7_1712.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1712) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=772734666483 ops=4435482 p=12 *)
Lemma bsim_1712_00 : halts (TM_from_str "1RB---_1RC1RA_1RD0RB_0RE1RD_1LF1RC_0LG0LF_1RD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 4435498). vm_cast_no_check (eq_refl (Some true)). Qed.
