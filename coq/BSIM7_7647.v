(* BSIM7_7647.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7647) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135095524595145 ops=26803987 p=12 *)
Lemma bsim_7647_00 : halts (TM_from_str "1RB0LC_1RC0LD_1LD1RF_1RA1LE_0RA1RB_0RD1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26804003). vm_cast_no_check (eq_refl (Some true)). Qed.
