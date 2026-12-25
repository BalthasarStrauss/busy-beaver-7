(* BSIM7_106.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 106) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=443817774170 ops=86371039 p=12 *)
Lemma bsim_106_00 : halts (TM_from_str "1RB1LE_1LC1RD_1RF1LA_1LE1LC_0LC1RC_0RG0RD_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 86371055). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=1122594570675144 ops=86846890 p=9 *)
Lemma bsim_106_01 : halts (TM_from_str "1RB0RE_0RC1RF_1LD1RG_1LE0LD_1LF1LD_1LB1RC_---0RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 86846906). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=74640849284 ops=93680929 p=8 *)
Lemma bsim_106_02 : halts (TM_from_str "1RB0LC_0LA1RD_1LA1LE_0RE---_1RF0LA_0RG1LG_1LB0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 93680945). vm_cast_no_check (eq_refl (Some true)). Qed.
