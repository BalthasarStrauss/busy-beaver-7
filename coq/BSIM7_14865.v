(* BSIM7_14865.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14865) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4390564545071 ops=22973178 p=8 *)
Lemma bsim_14865_00 : halts (TM_from_str "1RB1RC_1LB1RA_0RD1LF_1RE0LB_0RB0RG_0LC0LF_0RF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22973194). vm_cast_no_check (eq_refl (Some true)). Qed.
