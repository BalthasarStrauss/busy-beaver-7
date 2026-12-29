(* BSIM7_192.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 192) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10818359604 ops=487030 p=8 *)
Lemma bsim_192_00 : halts (TM_from_str "1RB0LG_0LC1RC_0LF1RD_1RE0RD_0RB---_1LA1LF_1LE0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487046). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10818359600 ops=487030 p=8 *)
Lemma bsim_192_01 : halts (TM_from_str "1RB0LG_0LC1RC_0LF1RD_1RE0RD_0RB---_1LA1LF_1LF0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487046). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=10818359602 ops=487030 p=8 *)
Lemma bsim_192_02 : halts (TM_from_str "1RB0LG_0LC1RC_0LF1RD_1RE0RD_0RB---_1LA1LF_1RC0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 487046). vm_cast_no_check (eq_refl (Some true)). Qed.
