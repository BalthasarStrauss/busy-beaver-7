(* BSIM7_14867.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14867) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15707139791878 ops=23044966 p=8 *)
Lemma bsim_14867_00 : halts (TM_from_str "1RB1LF_0RC0RA_1LD1LG_0LE---_1LA0LF_0LB0LG_1LF1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23044982). vm_cast_no_check (eq_refl (Some true)). Qed.
