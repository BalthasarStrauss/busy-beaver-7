(* BSIM7_17115.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17115) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=203590879894430 ops=23731417 p=8 *)
Lemma bsim_17115_00 : halts (TM_from_str "1RB0RC_1RC0LF_1LD1RA_0RC1LE_1RG1LB_0LG1LE_---1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23731433). vm_cast_no_check (eq_refl (Some true)). Qed.
