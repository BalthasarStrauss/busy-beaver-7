(* BSIM7_361.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 361) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23571789106 ops=686214 p=12 *)
Lemma bsim_361_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA0LG_1LG0LE_0LF---_1RA1RD_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 686230). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17678859352 ops=686214 p=12 *)
Lemma bsim_361_01 : halts (TM_from_str "1RB1RC_1RC1RG_0LD1LC_1RG1LE_1LC0LF_1LA---_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 686230). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=23571648956 ops=686214 p=12 *)
Lemma bsim_361_02 : halts (TM_from_str "1RB1RC_1RC1RG_0LD1LC_1RG1LE_1RC0LF_1LA---_0RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 686230). vm_cast_no_check (eq_refl (Some true)). Qed.
