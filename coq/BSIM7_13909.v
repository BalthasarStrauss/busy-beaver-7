(* BSIM7_13909.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13909) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33377085132 ops=22985630 p=12 *)
Lemma bsim_13909_00 : halts (TM_from_str "1RB1RE_1RC1LB_1RD0RG_1RE0RF_1LF1LG_---0LB_1LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22985646). vm_cast_no_check (eq_refl (Some true)). Qed.
