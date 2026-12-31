(* BSIM7_18064.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18064) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36431556588 ops=21743569 p=12 *)
Lemma bsim_18064_00 : halts (TM_from_str "1RB0LF_0RC1RA_0RD0LE_1RE0RG_1LA0RC_1LB1LC_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21743585). vm_cast_no_check (eq_refl (Some true)). Qed.
