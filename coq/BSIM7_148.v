(* BSIM7_148.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 148) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45207053003865 ops=20769865 p=10 *)
Lemma bsim_148_00 : halts (TM_from_str "1RB0RF_1LC1RD_1LA0LC_1RE---_0LA1RF_1RG0LA_1RB0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20769881). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=42063177647 ops=30184845 p=3 *)
Lemma bsim_148_01 : halts (TM_from_str "1RB0RA_0LB1RC_1RD0LF_1LE0LA_1LG1LF_1LC1LD_0RD---") c0.
Proof. apply (accel_halts _ 3 (N.to_nat 200000) 30184861). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=2605074012732 ops=38110751 p=12 *)
Lemma bsim_148_02 : halts (TM_from_str "1RB1LF_0RC---_1RD0LB_0RE0RD_1LF1RD_0LG0LC_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38110767). vm_cast_no_check (eq_refl (Some true)). Qed.
