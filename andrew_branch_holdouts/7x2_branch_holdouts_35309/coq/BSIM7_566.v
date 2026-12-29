(* BSIM7_566.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 566) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62095651933 ops=1159519 p=12 *)
Lemma bsim_566_00 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0LE_0LA1LD_---0RA_1LD1LG_0LC1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1159535). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=62095651929 ops=1159519 p=12 *)
Lemma bsim_566_01 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0LE_0LA1LD_---0RA_1LD1LG_0LC1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1159535). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=62095651949 ops=1159520 p=12 *)
Lemma bsim_566_02 : halts (TM_from_str "1RB1LF_1RC0RB_0LD0LE_0LA1LD_---0RA_1LD1LG_0LC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1159536). vm_cast_no_check (eq_refl (Some true)). Qed.
