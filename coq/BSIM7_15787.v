(* BSIM7_15787.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15787) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74872514359947 ops=22792366 p=12 *)
Lemma bsim_15787_00 : halts (TM_from_str "1RB0LE_1LC1RG_1LD0LC_1RA0RG_0LE1RF_0RD---_1RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22792382). vm_cast_no_check (eq_refl (Some true)). Qed.
