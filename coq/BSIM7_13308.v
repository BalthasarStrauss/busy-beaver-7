(* BSIM7_13308.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13308) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97441694181742 ops=21781223 p=12 *)
Lemma bsim_13308_00 : halts (TM_from_str "1RB0RD_0RC0RD_1LA0LC_0RE0LF_1RF1RD_1LC1RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21781239). vm_cast_no_check (eq_refl (Some true)). Qed.
