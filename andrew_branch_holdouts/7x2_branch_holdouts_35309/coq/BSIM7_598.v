(* BSIM7_598.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 598) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19054630859 ops=1391185 p=6 *)
Lemma bsim_598_00 : halts (TM_from_str "1RB0RB_1RC0LF_1RD0RB_0RE0LE_1RF0RA_1LB1RG_0LB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 1391201). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=105156237626 ops=1394882 p=12 *)
Lemma bsim_598_01 : halts (TM_from_str "1RB0RF_1LC0LD_0LD1LC_0RE0LC_1RA1RF_0LG0RC_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1394898). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20729561021 ops=1395594 p=8 *)
Lemma bsim_598_02 : halts (TM_from_str "1RB0LA_1RC0LC_0RD1RG_1LE1RA_0LF0RE_---1LA_0RA1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 1395610). vm_cast_no_check (eq_refl (Some true)). Qed.
