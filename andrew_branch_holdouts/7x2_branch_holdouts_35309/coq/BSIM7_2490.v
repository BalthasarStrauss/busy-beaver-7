(* BSIM7_2490.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2490) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19883202115797 ops=17141431 p=12 *)
Lemma bsim_2490_00 : halts (TM_from_str "1RB1RE_1RC0RE_0RD0RB_1RE0LB_1LF0LG_0LA0LF_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 17141447). vm_cast_no_check (eq_refl (Some true)). Qed.
