(* BSIM7_11060.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11060) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80361619866726 ops=26164157 p=12 *)
Lemma bsim_11060_00 : halts (TM_from_str "1RB1RG_1RC0RA_1LD0LC_1RF1RE_0RB1RF_1LC1RE_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26164173). vm_cast_no_check (eq_refl (Some true)). Qed.
