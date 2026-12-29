(* BSIM7_2021.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2021) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3192621460719 ops=8182040 p=12 *)
Lemma bsim_2021_00 : halts (TM_from_str "1RB1RA_1RC0LG_1LD0RF_0RA0LE_0RA1LF_0LD1RD_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 8182056). vm_cast_no_check (eq_refl (Some true)). Qed.
