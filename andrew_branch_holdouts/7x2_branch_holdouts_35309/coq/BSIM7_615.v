(* BSIM7_615.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 615) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=153905718941 ops=1502257 p=12 *)
Lemma bsim_615_00 : halts (TM_from_str "1RB0LF_1LC1RE_1RE0LD_1LB0LA_1LF0RE_1LG---_0RB0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1502273). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123122140717 ops=1507559 p=12 *)
Lemma bsim_615_01 : halts (TM_from_str "1RB0LE_1LC1RG_0LD0LC_1RE1RB_1RF---_0LB1RD_0RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507575). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=123121019633 ops=1507559 p=12 *)
Lemma bsim_615_02 : halts (TM_from_str "1RB0LE_1LC1RG_0LD0LC_1RE1RB_1RF---_0RA1RD_0RA0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507575). vm_cast_no_check (eq_refl (Some true)). Qed.
