(* BSIM7_931.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 931) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21792040876 ops=26644947 p=8 *)
Lemma bsim_931_00 : halts (TM_from_str "1RB0LF_0RC1RF_1RD0LA_0RE0RA_0LF---_1LA0RG_1LF0RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26644963). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=7048509570144 ops=26684139 p=12 *)
Lemma bsim_931_01 : halts (TM_from_str "1RB0RE_0RC1RG_1LD0RB_0LE1LD_1RF0LD_1RB---_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26684155). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=228698849206161 ops=26983670 p=10 *)
Lemma bsim_931_02 : halts (TM_from_str "1RB1LG_1LC0RA_1LE1RD_0RC0RB_0LA0LF_0LC---_1LD0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26983686). vm_cast_no_check (eq_refl (Some true)). Qed.
