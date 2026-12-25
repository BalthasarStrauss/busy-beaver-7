(* BSIM7_1211.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1211) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6281765840992 ops=21852341 p=8 *)
Lemma bsim_1211_00 : halts (TM_from_str "1RB0RF_1LC0LC_1RD1LB_1LC1RE_0RG1RA_1RE1RF_1RD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21852357). vm_cast_no_check (eq_refl (Some true)). Qed.
