(* BSIM7_6720.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6720) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55829386193 ops=28309668 p=12 *)
Lemma bsim_6720_00 : halts (TM_from_str "1RB0RD_1LC0LF_0RD1LB_1RF1LE_0LD1RF_0RA1LG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28309684). vm_cast_no_check (eq_refl (Some true)). Qed.
