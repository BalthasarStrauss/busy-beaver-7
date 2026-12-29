(* BSIM7_533.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 533) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156859309147 ops=1082805 p=12 *)
Lemma bsim_533_00 : halts (TM_from_str "1RB0RG_1LC1LE_1LD1LC_0RB0LD_1RF0RC_1RA0RE_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1082821). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108744250208 ops=1084168 p=12 *)
Lemma bsim_533_01 : halts (TM_from_str "1RB1LG_0RC---_1LD0RC_0LE1LB_0RG1LF_0LA0RA_1RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084184). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=108743795116 ops=1084168 p=12 *)
Lemma bsim_533_02 : halts (TM_from_str "1RB1LG_0RC---_1LD0RC_0LE1LB_0RG1LF_0LA1RC_1RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1084184). vm_cast_no_check (eq_refl (Some true)). Qed.
