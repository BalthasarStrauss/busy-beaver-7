(* BSIM7_11588.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11588) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=171097835094 ops=34116828 p=12 *)
Lemma bsim_11588_00 : halts (TM_from_str "1RB---_1LC0RC_1RD1RC_1LE1RF_1LG1LD_1RE0LB_1LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34116844). vm_cast_no_check (eq_refl (Some true)). Qed.
