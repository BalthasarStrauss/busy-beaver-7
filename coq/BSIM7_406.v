(* BSIM7_406.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 406) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6017403888972 ops=20400279 p=10 *)
Lemma bsim_406_00 : halts (TM_from_str "1RB0LE_0RC1RA_0RD0RE_1LD0LE_1RF0LG_0RB---_1RA1LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20400295). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=71145674817334 ops=23287661 p=12 *)
Lemma bsim_406_01 : halts (TM_from_str "1RB0LD_1LC0RA_1RD0LC_0RE0RF_0LB1RA_1RG---_0RC1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23287677). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=69614720841459 ops=26594540 p=12 *)
Lemma bsim_406_02 : halts (TM_from_str "1RB0RF_1RC1RD_1RD0LC_1LE1RF_---1LC_1RG0RA_0LF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26594556). vm_cast_no_check (eq_refl (Some true)). Qed.
