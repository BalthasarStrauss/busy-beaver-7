(* BSIM7_740.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 740) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3277760043480 ops=29865552 p=8 *)
Lemma bsim_740_00 : halts (TM_from_str "1RB0LG_1RC0RB_1LD0RA_0LE0LC_1RF0LG_1RC0RE_0LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29865568). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=4241510759376 ops=29963298 p=8 *)
Lemma bsim_740_01 : halts (TM_from_str "1RB0RE_1RC0LC_1LB1LD_0LB1RA_1RF1RG_0LF0RB_1RA---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29963314). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=72287118936 ops=30342498 p=12 *)
Lemma bsim_740_02 : halts (TM_from_str "1RB0RD_0LC1RA_0RA1LB_1RE1RF_1LF1LB_0RG1LE_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30342514). vm_cast_no_check (eq_refl (Some true)). Qed.
