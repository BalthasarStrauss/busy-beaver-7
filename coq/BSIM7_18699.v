(* BSIM7_18699.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18699) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24443636552533 ops=24290520 p=12 *)
Lemma bsim_18699_00 : halts (TM_from_str "1RB0RD_1LC1RD_1LF1RA_0RE0LG_1RC1RD_---0LA_1LD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24290536). vm_cast_no_check (eq_refl (Some true)). Qed.
