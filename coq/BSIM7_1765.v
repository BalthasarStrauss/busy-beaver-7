(* BSIM7_1765.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1765) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68224002660063 ops=25974954 p=12 *)
Lemma bsim_1765_00 : halts (TM_from_str "1RB---_1RC1RD_1RD1RB_1LE1RF_1LC0LE_0RG1RF_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25974970). vm_cast_no_check (eq_refl (Some true)). Qed.
