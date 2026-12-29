(* BSIM7_12622.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8702597883663 ops=20909965 p=8 *)
Lemma bsim_12622_00 : halts (TM_from_str "1RB1RC_1LC---_0LE1RD_0RC1LA_1LF0RB_1RC1LG_1LA0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20909981). vm_cast_no_check (eq_refl (Some true)). Qed.
