(* BSIM7_5148.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5148) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55822353579 ops=28309668 p=12 *)
Lemma bsim_5148_00 : halts (TM_from_str "1RB0RF_1LC1LG_0RD1LB_0RA1LE_0LF1RA_1RD1LE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28309684). vm_cast_no_check (eq_refl (Some true)). Qed.
