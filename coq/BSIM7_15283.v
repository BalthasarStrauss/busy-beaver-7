(* BSIM7_15283.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15283) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50781712266 ops=26399627 p=12 *)
Lemma bsim_15283_00 : halts (TM_from_str "1RB1LF_1LC1RA_1RE1LD_0LC0LE_0LA0RC_0RB1LG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26399643). vm_cast_no_check (eq_refl (Some true)). Qed.
