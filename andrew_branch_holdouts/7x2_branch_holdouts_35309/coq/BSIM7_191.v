(* BSIM7_191.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 191) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10818359588 ops=487028 p=8 *)
Lemma bsim_191_00 : halts (TM_from_str "1RB0LG_0LC1RC_0LF1RD_1RE0RD_0RB---_1LA1LF_0RC0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487044). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10818359586 ops=487028 p=8 *)
Lemma bsim_191_01 : halts (TM_from_str "1RB0LG_0LC1RC_0LF1RD_1RE0RD_0RB---_1LA1LF_1LA0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487044). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10818359580 ops=487028 p=8 *)
Lemma bsim_191_02 : halts (TM_from_str "1RB0LG_0LC1RC_0LF1RD_1RE0RD_0RB---_1LA1LF_1LC0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487044). vm_cast_no_check (eq_refl (Some true)). Qed.
