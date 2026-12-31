(* BSIM7_16768.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16768) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89846894188733 ops=23006119 p=12 *)
Lemma bsim_16768_00 : halts (TM_from_str "1RB0RG_1RC0LE_1LD1RG_1LA0LD_0RA0RF_0LG---_1RE0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23006135). vm_cast_no_check (eq_refl (Some true)). Qed.
