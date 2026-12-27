(* BSIM7_3351.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3351) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50040122621465 ops=38400419 p=12 *)
Lemma bsim_3351_00 : halts (TM_from_str "1RB1LA_1LC1RE_0RB0LD_1LC0LD_0RA1LF_0RG1RF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38400435). vm_cast_no_check (eq_refl (Some true)). Qed.
