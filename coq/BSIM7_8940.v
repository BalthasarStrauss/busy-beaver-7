(* BSIM7_8940.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8940) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=197228238391 ops=41121967 p=5 *)
Lemma bsim_8940_00 : halts (TM_from_str "1RB0LF_1LC0RB_0LE1LD_1LB1LE_1RA0LF_0LG1RB_1LE---") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 41121983). vm_cast_no_check (eq_refl (Some true)). Qed.
