(* BSIM7_9790.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9790) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145307086704 ops=42884058 p=12 *)
Lemma bsim_9790_00 : halts (TM_from_str "1RB0LC_1LC1RA_1LE1LD_1LB0LE_1LA1RF_0RG0RC_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42884074). vm_cast_no_check (eq_refl (Some true)). Qed.
