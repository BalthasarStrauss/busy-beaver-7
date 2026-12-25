(* BSIM7_819.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 819) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156773260225253 ops=34325694 p=8 *)
Lemma bsim_819_00 : halts (TM_from_str "1RB0LE_1RC0RF_1RD0LG_0RE---_1LA0LB_1RG0RA_0LA1RC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34325710). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=96358307587834 ops=34448138 p=12 *)
Lemma bsim_819_01 : halts (TM_from_str "1RB1LE_1LC0RB_0LG0LD_1LE---_1RF0LE_0LA0RA_0LF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34448154). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=99447448320 ops=34493086 p=12 *)
Lemma bsim_819_02 : halts (TM_from_str "1RB1LD_0LB0RC_0LD0RE_1LA1LC_---1RF_0RG1RD_1RB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34493102). vm_cast_no_check (eq_refl (Some true)). Qed.
