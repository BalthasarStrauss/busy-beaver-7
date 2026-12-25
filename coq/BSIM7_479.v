(* BSIM7_479.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 479) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=683488317499 ops=48018738 p=12 *)
Lemma bsim_479_00 : halts (TM_from_str "1RB0LE_1LB0RC_1LD0RD_1LA0RD_0LF---_0LG0RG_1LD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018754). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=939782902041 ops=48018738 p=12 *)
Lemma bsim_479_01 : halts (TM_from_str "1RB0LG_0RC1RC_0LD0LE_0LE0RE_1LF1RE_1LA0RF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48018754). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=245543622889469 ops=51340328 p=7 *)
Lemma bsim_479_02 : halts (TM_from_str "1RB1RG_1LC1RB_1RA1LD_0LE1LD_0LF1RC_1LB---_1RD0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 51340344). vm_cast_no_check (eq_refl (Some true)). Qed.
