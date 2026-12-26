(* BSIM7_1667.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1667) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34002163657949 ops=23956176 p=12 *)
Lemma bsim_1667_00 : halts (TM_from_str "1RB1LG_1LC1LF_1LE1RD_1LF0RC_1RC1LB_0LA1LE_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23956192). vm_cast_no_check (eq_refl (Some true)). Qed.
