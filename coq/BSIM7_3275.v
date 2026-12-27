(* BSIM7_3275.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3275) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76365040496713 ops=34737663 p=12 *)
Lemma bsim_3275_00 : halts (TM_from_str "1RB---_0LB1RC_1LD0RF_0RE0LD_1LC1RE_1RA1RG_0RB1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34737679). vm_cast_no_check (eq_refl (Some true)). Qed.
