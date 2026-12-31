(* BSIM7_15627.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15627) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82810844059387 ops=26898288 p=12 *)
Lemma bsim_15627_00 : halts (TM_from_str "1RB1LD_0LC0RB_0RA0RD_1LE1LG_0LF0RA_1LA0LB_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26898304). vm_cast_no_check (eq_refl (Some true)). Qed.
