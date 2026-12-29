(* BSIM7_13588.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13588) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56284161762873 ops=21088385 p=12 *)
Lemma bsim_13588_00 : halts (TM_from_str "1RB0RG_1LC1RE_0LD0LC_1RE1RB_1RF---_0RA1RG_0RC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21088401). vm_cast_no_check (eq_refl (Some true)). Qed.
