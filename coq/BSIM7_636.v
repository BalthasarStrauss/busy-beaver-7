(* BSIM7_636.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 636) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85440559044 ops=21842606 p=12 *)
Lemma bsim_636_00 : halts (TM_from_str "1RB0RF_1RC1LE_0RD1LG_1LD0LB_0LF0LA_1LA1LC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21842622). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=58520026569 ops=21975591 p=12 *)
Lemma bsim_636_01 : halts (TM_from_str "1RB0RE_1LC1RA_---0LD_1LA1LD_1LG1LF_0LE1RG_0RB1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21975607). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=40696687816949 ops=22070066 p=12 *)
Lemma bsim_636_02 : halts (TM_from_str "1RB---_1LC0RE_0LC0LD_1LA1RF_0RF1RE_0LG1RC_1RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22070082). vm_cast_no_check (eq_refl (Some true)). Qed.
