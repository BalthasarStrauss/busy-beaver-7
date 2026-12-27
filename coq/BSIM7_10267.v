(* BSIM7_10267.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10267) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6206309058361 ops=43890277 p=12 *)
Lemma bsim_10267_00 : halts (TM_from_str "1RB0RD_1LC0RD_0LD0LB_1RE0LG_0RF0RE_0LA1LA_0LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43890293). vm_cast_no_check (eq_refl (Some true)). Qed.
