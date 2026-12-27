(* BSIM7_7408.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7408) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101009534852 ops=21369289 p=12 *)
Lemma bsim_7408_00 : halts (TM_from_str "1RB0RC_1RC1LE_1RD0RB_0LB1LA_0RF0LF_1LD0LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21369305). vm_cast_no_check (eq_refl (Some true)). Qed.
