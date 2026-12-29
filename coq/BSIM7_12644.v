(* BSIM7_12644.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12644) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20334990399962 ops=23887626 p=12 *)
Lemma bsim_12644_00 : halts (TM_from_str "1RB1RA_1LC0RA_0LF1RD_0RB1LE_1LA0LD_1LG0LA_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23887642). vm_cast_no_check (eq_refl (Some true)). Qed.
