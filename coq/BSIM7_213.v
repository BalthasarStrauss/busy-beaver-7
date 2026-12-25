(* BSIM7_213.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 213) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6001434790770 ops=26093619 p=12 *)
Lemma bsim_213_00 : halts (TM_from_str "1RB1LA_1LC0RA_1LD0LC_1LE0LB_1RB0LF_0LG---_0LD0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26093635). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=308915790361755 ops=29918745 p=12 *)
Lemma bsim_213_01 : halts (TM_from_str "1RB0LF_1LC0RB_0LF0LD_1LE0RA_1LA1LD_1RB0LG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29918761). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=78756618249429 ops=84850331 p=12 *)
Lemma bsim_213_02 : halts (TM_from_str "1RB0RE_1LC0RG_0RA0LD_1LB1LE_0LC0RF_0LG---_1RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 84850347). vm_cast_no_check (eq_refl (Some true)). Qed.
