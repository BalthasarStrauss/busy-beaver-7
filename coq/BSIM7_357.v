(* BSIM7_357.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 357) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70969272680921 ops=32385220 p=12 *)
Lemma bsim_357_00 : halts (TM_from_str "1RB0RF_1RC0LD_0RD0RC_1LE1LF_1LA---_1RC1LG_1LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32385236). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=96958280605799 ops=38676616 p=12 *)
Lemma bsim_357_01 : halts (TM_from_str "1RB0LC_1RC1RB_1LD0RF_1LA1RE_1LB0RC_0RG1LF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38676632). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=116795568456 ops=65854273 p=12 *)
Lemma bsim_357_02 : halts (TM_from_str "1RB1LE_0LC1RB_1LA0RD_1RC0RD_0RF---_0LG1LF_0LB1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 65854289). vm_cast_no_check (eq_refl (Some true)). Qed.
