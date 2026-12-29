(* BSIM7_13425.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13425) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=132616778598664 ops=35584934 p=12 *)
Lemma bsim_13425_00 : halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_1LC0LD_0RA1RC_0RB1RF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35584950). vm_cast_no_check (eq_refl (Some true)). Qed.
