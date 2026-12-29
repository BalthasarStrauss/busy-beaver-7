(* BSIM7_3509.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3509) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51152014493835 ops=30739549 p=12 *)
Lemma bsim_3509_00 : halts (TM_from_str "1RB---_1RC0LE_1LD1RF_0LE0LD_1RF1RG_0RB0RG_1LD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30739565). vm_cast_no_check (eq_refl (Some true)). Qed.
