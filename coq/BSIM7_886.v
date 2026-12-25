(* BSIM7_886.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 886) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47019148609455 ops=30254034 p=12 *)
Lemma bsim_886_00 : halts (TM_from_str "1RB0LE_0RC0RG_0LD0LF_1LA0RF_0RF1LF_1LC---_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30254050). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=146721182961095 ops=30369601 p=12 *)
Lemma bsim_886_01 : halts (TM_from_str "1RB0LD_1RC0RG_1RD0RF_1LA1LE_0LA1RA_0RB---_1RE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30369617). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=54281433724 ops=30744712 p=12 *)
Lemma bsim_886_02 : halts (TM_from_str "1RB0LB_1RC1RE_0RD0LA_1RE1RF_1LA0RG_1LC1RF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30744728). vm_cast_no_check (eq_refl (Some true)). Qed.
