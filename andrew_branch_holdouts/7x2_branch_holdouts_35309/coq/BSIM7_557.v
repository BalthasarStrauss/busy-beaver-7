(* BSIM7_557.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 557) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62135979372 ops=1114447 p=12 *)
Lemma bsim_557_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_1LE1LG_1RF0LD_0LA1LF_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1114463). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=17766531938 ops=1117382 p=4 *)
Lemma bsim_557_01 : halts (TM_from_str "1RB---_1LB0RC_0RF1RD_1LE1RB_1LF0LD_1LG1LD_0LA0LB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 1117398). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=46754100264 ops=1122386 p=8 *)
Lemma bsim_557_02 : halts (TM_from_str "1RB0RA_0RC0LG_1LD1LE_1LE0LB_1LA1RF_1RE0LC_---1LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 1122402). vm_cast_no_check (eq_refl (Some true)). Qed.
