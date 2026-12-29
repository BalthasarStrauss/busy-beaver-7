(* BSIM7_12740.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12740) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96358252713533 ops=35362697 p=12 *)
Lemma bsim_12740_00 : halts (TM_from_str "1RB0LA_0LC0RD_---1LA_1RE1LA_1LF0RE_0LG0LA_0LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35362713). vm_cast_no_check (eq_refl (Some true)). Qed.
