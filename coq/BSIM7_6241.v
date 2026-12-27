(* BSIM7_6241.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6241) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26678128823 ops=37971848 p=4 *)
Lemma bsim_6241_00 : halts (TM_from_str "1RB0RF_1LC0LD_1RD0LB_0LG0RE_1RA0RA_1RE---_0RC1LF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 37971864). vm_cast_no_check (eq_refl (Some true)). Qed.
