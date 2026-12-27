(* BSIM7_6021.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6021) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84281774467435 ops=35899151 p=12 *)
Lemma bsim_6021_00 : halts (TM_from_str "1RB1RE_0RC1RG_1LD1LC_0RA1LE_1RF0RA_1LC0LC_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35899167). vm_cast_no_check (eq_refl (Some true)). Qed.
