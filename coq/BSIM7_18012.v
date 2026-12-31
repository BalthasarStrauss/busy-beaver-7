(* BSIM7_18012.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18012) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27429204621752 ops=20295580 p=12 *)
Lemma bsim_18012_00 : halts (TM_from_str "1RB0RB_0RC0LC_1RD1RA_0LE1RF_0RA1LD_1RG1LE_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20295596). vm_cast_no_check (eq_refl (Some true)). Qed.
