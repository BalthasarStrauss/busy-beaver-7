(* BSIM7_407.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 407) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32182291914 ops=742411 p=12 *)
Lemma bsim_407_00 : halts (TM_from_str "1RB---_0RC0RF_1RD0RF_1RE1LA_1RF1RB_1LG0LF_1RE1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 742427). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61088756986 ops=744157 p=10 *)
Lemma bsim_407_01 : halts (TM_from_str "1RB0RE_1LC0LG_0LA1LD_1LE0LC_1RA0LF_1LE0RG_---1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744173). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=61088756986 ops=744157 p=10 *)
Lemma bsim_407_02 : halts (TM_from_str "1RB0RE_1LC0LG_0LA1LD_1LE0LC_1RA0LF_1LE1RG_---1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 744173). vm_cast_no_check (eq_refl (Some true)). Qed.
