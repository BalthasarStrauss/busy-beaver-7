(* BSIM7_016.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16291586391 ops=622775 p=12 *)
Lemma bsim_016_00 : halts (TM_from_str "1RB---_0LC1LG_1LD1RC_1RE1LB_0LF0RE_0RD1LF_0LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 622791). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16291586394 ops=622775 p=12 *)
Lemma bsim_016_01 : halts (TM_from_str "1RB---_0LC1LG_1LD1RC_1RE1LB_0LF0RE_0RD1LF_0LB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 622791). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=16291586391 ops=622775 p=12 *)
Lemma bsim_016_02 : halts (TM_from_str "1RB---_0LC1LG_1LD1RC_1RE1LB_0LF0RE_0RD1LF_0LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 622791). vm_cast_no_check (eq_refl (Some true)). Qed.
