(* BSIM7_2172.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2172) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10145660191488 ops=30695605 p=12 *)
Lemma bsim_2172_00 : halts (TM_from_str "1RB0LF_1LC0LE_1RA1RD_0RG0RE_1RF0RC_1LA0LF_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30695621). vm_cast_no_check (eq_refl (Some true)). Qed.
