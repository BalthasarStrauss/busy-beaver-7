(* BSIM7_2466.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2466) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22046576302 ops=16698990 p=6 *)
Lemma bsim_2466_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_0LE1LG_1LA0LF_1LE1LB_0LB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 16699006). vm_cast_no_check (eq_refl (Some true)). Qed.
