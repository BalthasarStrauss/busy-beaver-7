(* BSIM7_488.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 488) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134329743064042 ops=34697351 p=12 *)
Lemma bsim_488_00 : halts (TM_from_str "1RB---_1LC1RA_0RD0LC_1LB1LE_1RF1RC_1RB0RG_0RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34697367). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=128669913311777 ops=35888781 p=12 *)
Lemma bsim_488_01 : halts (TM_from_str "1RB0LE_1RC1LD_1LB0RA_1LG0LA_0LF1LD_---1LD_1LA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35888797). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61600423275444 ops=37082457 p=12 *)
Lemma bsim_488_02 : halts (TM_from_str "1RB0RE_1LC1LB_0RD0LB_1RA1RD_0RF1LE_1RG1RC_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37082473). vm_cast_no_check (eq_refl (Some true)). Qed.
