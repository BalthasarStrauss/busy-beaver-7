(* BSIM7_4032.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4032) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89048897430211 ops=41132906 p=12 *)
Lemma bsim_4032_00 : halts (TM_from_str "1RB---_1RC1LF_0RD0RC_1LE1RC_0LB1LE_1RE0LG_0LF1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41132922). vm_cast_no_check (eq_refl (Some true)). Qed.
