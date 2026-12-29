(* BSIM7_6805.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6805) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1513710571943897 ops=211205697 p=12 *)
Lemma bsim_6805_00 : halts (TM_from_str "1RB1LA_1LC1RE_1LD0LC_0RB0LC_0RA1RF_0RG---_0RB0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 211205713). vm_cast_no_check (eq_refl (Some true)). Qed.
