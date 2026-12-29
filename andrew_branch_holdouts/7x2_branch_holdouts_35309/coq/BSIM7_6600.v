(* BSIM7_6600.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6600) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=11486529597 ops=131062192 p=12 *)
Lemma bsim_6600_00 : halts (TM_from_str "1RB0LD_1RC1RD_1LA1RF_1RE0LC_0RA0RG_1RC0RB_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 131062208). vm_cast_no_check (eq_refl (Some true)). Qed.
