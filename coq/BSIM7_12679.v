(* BSIM7_12679.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12679) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93636574501462 ops=28283278 p=8 *)
Lemma bsim_12679_00 : halts (TM_from_str "1RB0LC_1LC1RF_1LE1LD_0LC---_1LF0RA_1RG0LE_0RB0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28283294). vm_cast_no_check (eq_refl (Some true)). Qed.
