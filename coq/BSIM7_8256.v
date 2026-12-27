(* BSIM7_8256.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8256) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96958257396545 ops=38676616 p=12 *)
Lemma bsim_8256_00 : halts (TM_from_str "1RB0LC_1RC1RB_1LD0RF_1LA1RE_1LB0RC_0RG1RE_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38676632). vm_cast_no_check (eq_refl (Some true)). Qed.
