(* BSIM7_12916.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12916) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=154474911545530 ops=40435805 p=12 *)
Lemma bsim_12916_00 : halts (TM_from_str "1RB1LD_0LC0RD_1RA1LC_1LE0LC_1RF0RB_---0RG_1RC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40435821). vm_cast_no_check (eq_refl (Some true)). Qed.
