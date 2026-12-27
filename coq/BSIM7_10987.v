(* BSIM7_10987.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10987) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18127708434918 ops=46476486 p=4 *)
Lemma bsim_10987_00 : halts (TM_from_str "1RB0RD_1RC1RD_1LD1RG_1RA1LE_1RE0LF_0LB1LD_0RC---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 46476502). vm_cast_no_check (eq_refl (Some true)). Qed.
