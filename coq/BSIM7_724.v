(* BSIM7_724.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 724) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39211517277 ops=21860058 p=12 *)
Lemma bsim_724_00 : halts (TM_from_str "1RB1LF_1RC1LC_0LD1RE_1LB1LD_1RG1RF_1RB0LA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21860074). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27664111892732 ops=21928314 p=10 *)
Lemma bsim_724_01 : halts (TM_from_str "1RB1RA_0RC0LF_1RD1RA_1RE---_1RF1LB_1LG1LF_0RE0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21928330). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=20213219598 ops=21983001 p=12 *)
Lemma bsim_724_02 : halts (TM_from_str "1RB1RG_1RC1RA_0LD0LE_0RA0LE_1LC1RF_0RE1LC_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21983017). vm_cast_no_check (eq_refl (Some true)). Qed.
