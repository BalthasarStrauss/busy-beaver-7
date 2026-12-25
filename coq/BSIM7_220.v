(* BSIM7_220.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 220) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20807270326837 ops=21709406 p=12 *)
Lemma bsim_220_00 : halts (TM_from_str "1RB1RG_0LB0RC_1RD0RA_1LE1RA_0RF0LE_0LD1RA_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21709422). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=449268138461766 ops=84784826 p=12 *)
Lemma bsim_220_01 : halts (TM_from_str "1RB0LC_0RC1RE_1LD0LA_1LA0LF_---0RD_0RG0RF_1LC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 84784842). vm_cast_no_check (eq_refl (Some true)). Qed.
