(* BSIM7_6006.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6006) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=176060151468538 ops=34092035 p=12 *)
Lemma bsim_6006_00 : halts (TM_from_str "1RB0LA_0RC0RB_1RD1RF_0RE0RG_1LE1RF_1RA1LF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34092051). vm_cast_no_check (eq_refl (Some true)). Qed.
