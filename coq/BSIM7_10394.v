(* BSIM7_10394.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10394) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=472023742350921 ops=44377753 p=12 *)
Lemma bsim_10394_00 : halts (TM_from_str "1RB0RA_1RC0LB_1RD0RB_0RE0RD_1LF1LG_0LE---_1RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44377769). vm_cast_no_check (eq_refl (Some true)). Qed.
