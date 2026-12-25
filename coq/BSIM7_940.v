(* BSIM7_940.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 940) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3393178158173 ops=29963367 p=8 *)
Lemma bsim_940_00 : halts (TM_from_str "1RB1RF_1LC0RA_1RB0LD_1LE1LG_0RE0LB_0RB0RD_1LC---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29963383). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46265177717 ops=30184530 p=3 *)
Lemma bsim_940_01 : halts (TM_from_str "1RB1RC_1LC0RA_1RG0RD_0LG0LE_1LF---_0RF1LB_0RE1RA") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 30184546). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=58773843432788 ops=30254022 p=12 *)
Lemma bsim_940_02 : halts (TM_from_str "1RB0LG_0RC0RB_1LD1LA_0LE0LF_1LA0RF_1LD---_0RC1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254038). vm_cast_no_check (eq_refl (Some true)). Qed.
