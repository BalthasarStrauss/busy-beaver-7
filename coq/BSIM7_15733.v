(* BSIM7_15733.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15733) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31636149268289 ops=27253286 p=12 *)
Lemma bsim_15733_00 : halts (TM_from_str "1RB0RA_0RC1RF_1LD0LG_0LE0LD_0RF0LF_1RA1RC_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27253302). vm_cast_no_check (eq_refl (Some true)). Qed.
