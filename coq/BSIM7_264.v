(* BSIM7_264.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 264) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33686796328072 ops=20386963 p=7 *)
Lemma bsim_264_00 : halts (TM_from_str "1RB0RD_1RC0LA_1LD1RF_1LE0LD_0RC1LG_0RA0RC_0LE---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20386979). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=140243418412 ops=20819937 p=6 *)
Lemma bsim_264_01 : halts (TM_from_str "1RB---_0LC0RB_1LE0RD_1LB1LA_1LF0LG_1RG1LD_0RD0RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 20819953). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=26371179580076 ops=21488125 p=12 *)
Lemma bsim_264_02 : halts (TM_from_str "1RB1LD_1LC1RF_1LA0RA_0LE---_1LF0LC_0LC1LG_0LE0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21488141). vm_cast_no_check (eq_refl (Some true)). Qed.
