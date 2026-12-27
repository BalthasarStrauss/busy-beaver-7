(* BSIM7_6211.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6211) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138517553631 ops=37768500 p=12 *)
Lemma bsim_6211_00 : halts (TM_from_str "1RB0RF_1RC1RA_1LD1RG_1RA1LE_0LC0LD_1RA---_0LE1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37768516). vm_cast_no_check (eq_refl (Some true)). Qed.
