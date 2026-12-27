(* BSIM7_6744.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6744) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=206244477289565 ops=31195575 p=12 *)
Lemma bsim_6744_00 : halts (TM_from_str "1RB0RF_1RC0RD_1LD0LC_1RA1LE_1RB0LC_1RD0RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31195591). vm_cast_no_check (eq_refl (Some true)). Qed.
