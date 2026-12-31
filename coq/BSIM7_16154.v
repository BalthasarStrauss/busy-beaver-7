(* BSIM7_16154.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16154) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3761255761836 ops=20591120 p=12 *)
Lemma bsim_16154_00 : halts (TM_from_str "1RB0RF_0RC0LG_1RD1LA_0RE---_1RF0RG_0LC1RA_0LC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20591136). vm_cast_no_check (eq_refl (Some true)). Qed.
