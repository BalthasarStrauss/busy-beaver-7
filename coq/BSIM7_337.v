(* BSIM7_337.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 337) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=214505402268710 ops=62512601 p=12 *)
Lemma bsim_337_00 : halts (TM_from_str "1RB0LF_1LC0RD_0LD1LA_0RE0RB_1LD0LA_0LB0LG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 62512617). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=297184461913 ops=64356955 p=12 *)
Lemma bsim_337_01 : halts (TM_from_str "1RB1RG_1LC1LG_1RD0LD_1LE0LF_1LB1LB_---1RC_1LB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 64356971). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1517874949788018 ops=98190047 p=12 *)
Lemma bsim_337_02 : halts (TM_from_str "1RB0RA_1LC0RC_1LE1LD_0LB1LG_1LF0LC_1RA0LC_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 98190063). vm_cast_no_check (eq_refl (Some true)). Qed.
