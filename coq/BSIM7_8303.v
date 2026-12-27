(* BSIM7_8303.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8303) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81034006865 ops=39022675 p=12 *)
Lemma bsim_8303_00 : halts (TM_from_str "1RB1RD_0LC1RE_1LD1LB_1RA0LG_---0RF_1RC1LB_1LA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39022691). vm_cast_no_check (eq_refl (Some true)). Qed.
