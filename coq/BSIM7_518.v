(* BSIM7_518.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 518) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57049697759 ops=26147882 p=12 *)
Lemma bsim_518_00 : halts (TM_from_str "1RB0LE_1LC1RA_1RG1RD_---1RE_1LF1LA_0LB1LF_1LB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26147898). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=57049708385 ops=26148103 p=12 *)
Lemma bsim_518_01 : halts (TM_from_str "1RB0LE_1LC1RA_1RF1RD_---1RE_1RF1LA_0LG0RC_0LB1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26148119). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=57049720970 ops=26148308 p=12 *)
Lemma bsim_518_02 : halts (TM_from_str "1RB1LF_1LC1LG_1LD0LB_1RE1RF_0RA1RE_1LA0RD_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26148324). vm_cast_no_check (eq_refl (Some true)). Qed.
