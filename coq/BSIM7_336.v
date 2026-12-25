(* BSIM7_336.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 336) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82385903556 ops=20857864 p=12 *)
Lemma bsim_336_00 : halts (TM_from_str "1RB0LF_1LC1RA_0LD0RD_1LA1RE_1LE0LB_1LG0RC_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20857880). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=178857128590394 ops=34747329 p=12 *)
Lemma bsim_336_01 : halts (TM_from_str "1RB0RE_1LC1RA_0RG0LD_1RA0LA_0LD0RF_0LB0RC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34747345). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=131824159679528 ops=40391982 p=12 *)
Lemma bsim_336_02 : halts (TM_from_str "1RB0RA_1LC0RA_0LF1LD_1LE0LG_0LB0LE_1LA0LG_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40391998). vm_cast_no_check (eq_refl (Some true)). Qed.
