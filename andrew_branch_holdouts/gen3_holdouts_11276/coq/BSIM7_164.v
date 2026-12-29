(* BSIM7_164.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 164) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61088232599 ops=744157 p=10 *)
Lemma bsim_164_00 : halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE0RG_1RG---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744173). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=61088232575 ops=744157 p=10 *)
Lemma bsim_164_01 : ~ halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 10 (N.to_nat 200000) 744173). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=61088232599 ops=744157 p=10 *)
Lemma bsim_164_02 : halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_0LG---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744173). vm_cast_no_check (eq_refl (Some true)). Qed.
