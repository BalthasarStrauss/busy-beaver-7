(* BSIM7_193.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 193) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51588112911990 ops=27689190 p=12 *)
Lemma bsim_193_00 : halts (TM_from_str "1RB1LC_1LA1LE_0LD---_1LB1LG_0RF1LE_0RD0LG_1RF0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27689206). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=101571963198233 ops=43740792 p=12 *)
Lemma bsim_193_01 : halts (TM_from_str "1RB0LF_1LC---_1LE1LD_1LC0RE_1RA0LB_1LC1RG_0RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=62833228581951 ops=47442812 p=8 *)
Lemma bsim_193_02 : halts (TM_from_str "1RB0RE_1RC0LB_0RD0RF_1RE---_0RF1LG_1LG1RA_1LA1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 47442828). vm_cast_no_check (eq_refl (Some true)). Qed.
