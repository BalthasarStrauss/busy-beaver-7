(* BSIM7_15740.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15740) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18437771201531 ops=27285965 p=7 *)
Lemma bsim_15740_00 : halts (TM_from_str "1RB0LG_0RC1RE_1RD0LC_1LE0RD_0LF1LD_0LA0LB_1LB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 27285981). vm_cast_no_check (eq_refl (Some true)). Qed.
