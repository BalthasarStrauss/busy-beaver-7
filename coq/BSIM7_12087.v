(* BSIM7_12087.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12087) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59579826440463 ops=21316199 p=12 *)
Lemma bsim_12087_00 : halts (TM_from_str "1RB0RD_1RC1RG_1LD0RF_1RF1LE_1LD0LE_---0RB_1RC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21316215). vm_cast_no_check (eq_refl (Some true)). Qed.
