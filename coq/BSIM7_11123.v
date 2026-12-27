(* BSIM7_11123.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11123) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61725203927713 ops=36569800 p=12 *)
Lemma bsim_11123_00 : halts (TM_from_str "1RB0LF_0RC0RD_1RD---_1RE1LA_1LF0RG_1LA0LF_0RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36569816). vm_cast_no_check (eq_refl (Some true)). Qed.
