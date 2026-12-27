(* BSIM7_6200.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6200) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38274154703061 ops=37596643 p=9 *)
Lemma bsim_6200_00 : halts (TM_from_str "1RB0RA_0LC0RA_1LD1RC_0LE1LB_1LF1LG_1LA0LC_0RD---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 37596659). vm_cast_no_check (eq_refl (Some true)). Qed.
