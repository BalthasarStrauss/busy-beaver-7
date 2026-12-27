(* BSIM7_5693.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5693) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52797799443315 ops=36116227 p=6 *)
Lemma bsim_5693_00 : halts (TM_from_str "1RB0RE_0RC0RD_1LD0LC_0LE1LB_1RG1RF_0LC---_0RA1RE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 36116243). vm_cast_no_check (eq_refl (Some true)). Qed.
