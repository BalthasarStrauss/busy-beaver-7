(* BSIM7_13102.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13102) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118728629752302 ops=39159233 p=12 *)
Lemma bsim_13102_00 : halts (TM_from_str "1RB0RB_0RC0RD_1RD1LE_0LE0LD_1RG1RF_1LD---_0RA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39159249). vm_cast_no_check (eq_refl (Some true)). Qed.
