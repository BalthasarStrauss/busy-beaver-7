(* BSIM7_409.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 409) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61088232598 ops=744157 p=10 *)
Lemma bsim_409_00 : halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE0RG_------") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744173). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61088232598 ops=744157 p=10 *)
Lemma bsim_409_01 : halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0LC_1RA0LF_1LE1RG_------") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744173). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61088582243 ops=744157 p=10 *)
Lemma bsim_409_02 : halts (TM_from_str "1RB0RE_1LC1RB_0LA1LD_1LE0RF_1RA0LD_0RG1LG_0LC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744173). vm_cast_no_check (eq_refl (Some true)). Qed.
