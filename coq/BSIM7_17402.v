(* BSIM7_17402.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17402) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9913626258363 ops=22479375 p=10 *)
Lemma bsim_17402_00 : halts (TM_from_str "1RB1RD_1RC1RF_1LD0RC_0RA0LE_0LD1LE_0RG---_0RC0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22479391). vm_cast_no_check (eq_refl (Some true)). Qed.
