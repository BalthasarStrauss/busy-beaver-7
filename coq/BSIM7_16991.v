(* BSIM7_16991.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16991) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18116218705678 ops=22034390 p=12 *)
Lemma bsim_16991_00 : halts (TM_from_str "1RB1RG_1LC1LD_1RF0LD_1RE0LB_1RF1LF_1RA0RD_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22034406). vm_cast_no_check (eq_refl (Some true)). Qed.
