(* BSIM7_943.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 943) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92348171930 ops=1632992 p=12 *)
Lemma bsim_943_00 : halts (TM_from_str "1RB1LG_0LC---_0LE1RD_0RC0RD_1LF1LA_0LA0RA_1LF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633008). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92346570384 ops=1632992 p=12 *)
Lemma bsim_943_01 : halts (TM_from_str "1RB1LG_0LC---_0LE1RD_0RC0RD_1LF1LA_0LA1LF_1LF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633008). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123126945400 ops=1632992 p=12 *)
Lemma bsim_943_02 : halts (TM_from_str "1RB1LG_0LC---_0LE1RD_0RC0RD_1LF1LA_0LA1LF_1RF1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1633008). vm_cast_no_check (eq_refl (Some true)). Qed.
