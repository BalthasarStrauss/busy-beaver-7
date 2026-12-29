(* BSIM7_243.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 243) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13580330570 ops=500771 p=12 *)
Lemma bsim_243_00 : halts (TM_from_str "1RB0LG_1RC1LF_1RD0RC_1LE0LE_0LB0RB_1LE0LA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 500787). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=11964558556 ops=502488 p=6 *)
Lemma bsim_243_01 : halts (TM_from_str "1RB1LA_0RC---_0RD0LD_1LE0RF_0LF0LG_1RC1RD_0LD0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 502504). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 CYC steps=3006994422 ops=503507 p=12 *)
Lemma bsim_243_02 : ~ halts (TM_from_str "1RB0RE_1LC1RF_1RD0LB_0RA0LA_1RC1LC_0LC1RG_0LF---") c0.
Proof. apply (accel_nonhalts _ 12 (N.to_nat 200000) 503523). vm_cast_no_check (eq_refl (Some false)). Qed.
