(* BSIM7_860.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 860) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89048845744021 ops=42209678 p=12 *)
Lemma bsim_860_00 : halts (TM_from_str "1RB0LF_0LC1LB_1RD1LA_0RE0RD_1LB1RD_0LA0LG_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42209694). vm_cast_no_check (eq_refl (Some true)). Qed.
