(* BSIM7_12468.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12468) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29019046948098 ops=25577890 p=12 *)
Lemma bsim_12468_00 : halts (TM_from_str "1RB---_0LB0RC_1RD0LE_0RE0RA_1RF0RG_1LG1RB_0LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25577906). vm_cast_no_check (eq_refl (Some true)). Qed.
