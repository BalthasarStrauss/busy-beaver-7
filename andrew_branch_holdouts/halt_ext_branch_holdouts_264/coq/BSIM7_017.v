(* BSIM7_017.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53464279986 ops=814800 p=8 *)
Lemma bsim_017_00 : halts (TM_from_str "1RB0RF_1LC1LB_1RD0LC_1LE1LF_1RA0RB_---1RG_0RD0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 814816). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=454979770951 ops=1725246 p=12 *)
Lemma bsim_017_01 : halts (TM_from_str "1RB1LD_0RC0RG_1LC1RD_1RE1LD_1RF0LE_0RA0LE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1725262). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=454979770955 ops=1725246 p=12 *)
Lemma bsim_017_02 : halts (TM_from_str "1RB1LD_0RC0RG_1LC1RD_1RE1LD_1RF0LE_0RA1LG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1725262). vm_cast_no_check (eq_refl (Some true)). Qed.
