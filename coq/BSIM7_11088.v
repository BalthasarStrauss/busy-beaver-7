(* BSIM7_11088.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11088) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134240884804795 ops=30811472 p=10 *)
Lemma bsim_11088_00 : halts (TM_from_str "1RB1LE_1RC0RB_0LD0RF_---0LA_0LF0RG_0RB1RG_1LD0LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30811488). vm_cast_no_check (eq_refl (Some true)). Qed.
