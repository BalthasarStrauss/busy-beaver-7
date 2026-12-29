(* BSIM7_4802.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4802) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18996304531 ops=13904763 p=8 *)
Lemma bsim_4802_00 : halts (TM_from_str "1RB0LG_0LC0RB_0RA1LD_0LE---_1LA0LF_1LE1RA_0RF0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 13904779). vm_cast_no_check (eq_refl (Some true)). Qed.
