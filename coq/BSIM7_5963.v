(* BSIM7_5963.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5963) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31467557281006 ops=27310363 p=12 *)
Lemma bsim_5963_00 : halts (TM_from_str "1RB0LE_1LC1RF_0LD0LC_0RE1RB_1RF0RG_0RA0RD_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27310379). vm_cast_no_check (eq_refl (Some true)). Qed.
