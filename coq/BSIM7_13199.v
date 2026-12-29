(* BSIM7_13199.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13199) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19147100400803 ops=30800084 p=8 *)
Lemma bsim_13199_00 : halts (TM_from_str "1RB0RC_1LC0RA_1RD0LB_1RF0LE_1RA1LF_0LC0RG_0LE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30800100). vm_cast_no_check (eq_refl (Some true)). Qed.
