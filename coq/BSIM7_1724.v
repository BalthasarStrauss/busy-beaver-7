(* BSIM7_1724.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1724) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10361022661272 ops=25525996 p=12 *)
Lemma bsim_1724_00 : halts (TM_from_str "1RB---_1RC1LD_1LB0RG_0LF1LE_0LB1LA_1LC0LG_0LB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25526012). vm_cast_no_check (eq_refl (Some true)). Qed.
