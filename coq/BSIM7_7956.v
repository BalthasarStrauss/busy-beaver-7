(* BSIM7_7956.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7956) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=285436529033598 ops=34773187 p=12 *)
Lemma bsim_7956_00 : halts (TM_from_str "1RB0LE_1RC1LE_0RD1RG_1LD1RA_1RG1RF_0LF0LB_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34773203). vm_cast_no_check (eq_refl (Some true)). Qed.
