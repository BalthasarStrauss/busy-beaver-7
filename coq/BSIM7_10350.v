(* BSIM7_10350.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10350) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76726978260048 ops=44087785 p=12 *)
Lemma bsim_10350_00 : halts (TM_from_str "1RB0RF_0RC0LC_1LD1RA_0LE0LD_1RB1LD_0RG---_0LG1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44087801). vm_cast_no_check (eq_refl (Some true)). Qed.
