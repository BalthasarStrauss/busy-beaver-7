(* BSIM7_12122.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12122) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301545669561 ops=24826835 p=12 *)
Lemma bsim_12122_00 : halts (TM_from_str "1RB0RA_1RC0LF_0RD0LD_1RE0RA_1LB1RG_1LB0LF_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.
