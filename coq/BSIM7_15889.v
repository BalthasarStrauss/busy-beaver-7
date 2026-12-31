(* BSIM7_15889.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15889) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72383068167610 ops=25667582 p=12 *)
Lemma bsim_15889_00 : halts (TM_from_str "1RB0RC_1LC1RE_1RA0LD_1LC0LD_0RF0RG_0RB0LB_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25667598). vm_cast_no_check (eq_refl (Some true)). Qed.
