(* BSIM7_394.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 394) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=489265518442 ops=79387023 p=12 *)
Lemma bsim_394_00 : halts (TM_from_str "1RB0RB_1RC1RA_1RD0RB_1LD0LE_---1LF_0LG1LC_1RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 79387039). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=313925236382 ops=81000890 p=12 *)
Lemma bsim_394_01 : halts (TM_from_str "1RB---_0LC0LA_1RG0LD_1LE1LC_1LF0RG_1LB1LF_1RE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 81000906). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=238719421497 ops=92211195 p=12 *)
Lemma bsim_394_02 : halts (TM_from_str "1RB1LE_1RC1RF_1RD1RG_1LE---_1LC1LA_1RB1LG_0RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 92211211). vm_cast_no_check (eq_refl (Some true)). Qed.
