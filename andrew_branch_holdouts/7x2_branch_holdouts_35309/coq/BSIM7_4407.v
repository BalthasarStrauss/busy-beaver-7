(* BSIM7_4407.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4407) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108372742535 ops=51875466 p=12 *)
Lemma bsim_4407_00 : halts (TM_from_str "1RB1RF_1RC1LF_0LD1RG_---1LE_1RA0LB_1LB0RA_0RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 51875482). vm_cast_no_check (eq_refl (Some true)). Qed.
