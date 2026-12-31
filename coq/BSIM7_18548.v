(* BSIM7_18548.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18548) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60610655552527 ops=23418189 p=12 *)
Lemma bsim_18548_00 : halts (TM_from_str "1RB1LE_1RC0RC_1LD0RB_1LA0LC_0LF1LA_1LG1LD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23418205). vm_cast_no_check (eq_refl (Some true)). Qed.
