(* BSIM7_10600.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10600) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84972125320 ops=28051834 p=12 *)
Lemma bsim_10600_00 : halts (TM_from_str "1RB0LE_1LC1RA_1RF1LD_1LE0RF_1LC1LA_1RG0RC_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28051850). vm_cast_no_check (eq_refl (Some true)). Qed.
