(* BSIM7_2469.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2469) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15716255250072 ops=17038574 p=12 *)
Lemma bsim_2469_00 : halts (TM_from_str "1RB0LF_1LC1RE_0RD0LC_0LB1LA_0RA0RG_1RD1LB_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17038590). vm_cast_no_check (eq_refl (Some true)). Qed.
