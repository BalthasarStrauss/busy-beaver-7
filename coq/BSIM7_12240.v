(* BSIM7_12240.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12240) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=241487802121088 ops=39939097 p=12 *)
Lemma bsim_12240_00 : halts (TM_from_str "1RB1LD_1RC0RA_1LD0RA_0LA0LE_0LC0LF_0LB1LG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39939113). vm_cast_no_check (eq_refl (Some true)). Qed.
