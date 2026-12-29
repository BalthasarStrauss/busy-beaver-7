(* BSIM7_14780.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14780) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105353890358 ops=23487478 p=9 *)
Lemma bsim_14780_00 : halts (TM_from_str "1RB1RF_1RC1RD_1LD0LD_0RA1LE_1RB0LC_1RG---_0RB0RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23487494). vm_cast_no_check (eq_refl (Some true)). Qed.
