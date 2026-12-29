(* BSIM7_317.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 317) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 CYC steps=27969004664 ops=1567380 p=12 *)
Lemma bsim_317_00 : ~ halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---0LB") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some false)). Qed.

(* BlockSim72 HALT steps=27969004688 ops=1567380 p=12 *)
Lemma bsim_317_01 : halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=27969004689 ops=1567380 p=12 *)
Lemma bsim_317_02 : halts (TM_from_str "1RB0LE_0RC1RF_1RD0RF_1LA1LG_1LA1LE_0RA1RB_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1567396). vm_cast_no_check (eq_refl (Some true)). Qed.
