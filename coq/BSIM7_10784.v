(* BSIM7_10784.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10784) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=270155303941894 ops=45267186 p=12 *)
Lemma bsim_10784_00 : halts (TM_from_str "1RB0RB_1RC1RB_0LD1RA_1LF1LE_0LG1LC_0RC---_0LC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45267202). vm_cast_no_check (eq_refl (Some true)). Qed.
