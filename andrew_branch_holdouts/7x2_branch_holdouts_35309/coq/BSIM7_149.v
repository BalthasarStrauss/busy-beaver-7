(* BSIM7_149.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 149) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12387517107 ops=477854 p=12 *)
Lemma bsim_149_00 : halts (TM_from_str "1RB---_1RC1LG_0RD0RC_1LE1LB_0LF1LA_1LB0RD_0LF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477870). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=18581123267 ops=477854 p=12 *)
Lemma bsim_149_01 : halts (TM_from_str "1RB---_1RC1LG_0RD0RC_1LE1LB_0LF1LA_1RA0RD_0LF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477870). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12387517107 ops=477854 p=12 *)
Lemma bsim_149_02 : halts (TM_from_str "1RB---_1RC1LG_0RD0RC_1LE1LB_0LF1RA_1LB0RD_0LF0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 477870). vm_cast_no_check (eq_refl (Some true)). Qed.
