(* BSIM7_2829.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2829) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37598593185817 ops=35463261 p=12 *)
Lemma bsim_2829_00 : halts (TM_from_str "1RB1RG_0RC0LF_1RD---_1LE1RA_0LB1LE_0LG0LE_1RD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35463277). vm_cast_no_check (eq_refl (Some true)). Qed.
