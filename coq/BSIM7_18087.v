(* BSIM7_18087.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18087) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33200857646198 ops=20511368 p=12 *)
Lemma bsim_18087_00 : halts (TM_from_str "1RB1LA_1RC1LD_0LA0RC_1LE1RD_1LF0LB_0LG1LE_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20511384). vm_cast_no_check (eq_refl (Some true)). Qed.
