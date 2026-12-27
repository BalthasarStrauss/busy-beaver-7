(* BSIM7_11026.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11026) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61572709876529 ops=22086644 p=12 *)
Lemma bsim_11026_00 : halts (TM_from_str "1RB1RG_1RC0RA_1RD1RF_0LD1LE_1LC0LF_1RA1LE_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22086660). vm_cast_no_check (eq_refl (Some true)). Qed.
