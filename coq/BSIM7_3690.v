(* BSIM7_3690.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3690) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3889251856429 ops=25159244 p=10 *)
Lemma bsim_3690_00 : halts (TM_from_str "1RB1RE_1LC0RA_0LD0LB_1LE1LB_0LF0RA_0LG0RG_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25159260). vm_cast_no_check (eq_refl (Some true)). Qed.
