(* BSIM7_554.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 554) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62136206938 ops=1114447 p=12 *)
Lemma bsim_554_00 : halts (TM_from_str "1RB---_1RC0RB_1LD0LG_1RB1LE_1LG0LF_1RG1LA_0LD0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1114463). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=62135638053 ops=1114447 p=12 *)
Lemma bsim_554_01 : halts (TM_from_str "1RB0RG_0RC0RB_1LD1RB_1LE1LA_1LF0LD_0LA1LF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1114463). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=77669433789 ops=1114447 p=12 *)
Lemma bsim_554_02 : halts (TM_from_str "1RB0RG_0RC0RB_1LD1RB_1LE1LA_1RF0LD_0LA1LF_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1114463). vm_cast_no_check (eq_refl (Some true)). Qed.
