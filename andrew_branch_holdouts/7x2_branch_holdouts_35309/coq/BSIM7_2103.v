(* BSIM7_2103.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2103) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3016141528543 ops=8560400 p=12 *)
Lemma bsim_2103_00 : halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_0RE0RD_0LF1RD_1LB---_0LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8560416). vm_cast_no_check (eq_refl (Some true)). Qed.
