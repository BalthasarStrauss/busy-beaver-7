(* BSIM7_936.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 936) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120525688584 ops=28368284 p=12 *)
Lemma bsim_936_00 : halts (TM_from_str "1RB1LA_1LC0RD_1LA0LB_1RE1RC_1LF0LA_1LG1LE_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28368300). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=290470695672 ops=28681373 p=8 *)
Lemma bsim_936_01 : halts (TM_from_str "1RB1RG_1RC0RB_1LD1RA_0LE0LD_1RE1LF_0RC0RC_1LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 28681389). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=94268558780 ops=28774047 p=12 *)
Lemma bsim_936_02 : halts (TM_from_str "1RB0LB_1RC0RD_0LC0LD_0LE1LD_0RF1RA_1RG---_1LA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28774063). vm_cast_no_check (eq_refl (Some true)). Qed.
