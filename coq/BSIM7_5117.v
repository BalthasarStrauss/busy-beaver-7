(* BSIM7_5117.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5117) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15628166415833 ops=24476527 p=12 *)
Lemma bsim_5117_00 : halts (TM_from_str "1RB---_0RC1RE_0RD1RF_1LD1RE_0RG0RC_1RA1LG_0LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24476543). vm_cast_no_check (eq_refl (Some true)). Qed.
