(* BSIM7_8335.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8335) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31365304462281 ops=39125534 p=8 *)
Lemma bsim_8335_00 : halts (TM_from_str "1RB1LG_0LC1RF_---1RD_0LE1RE_1LA0RF_1LD1RF_1LB0LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 39125550). vm_cast_no_check (eq_refl (Some true)). Qed.
