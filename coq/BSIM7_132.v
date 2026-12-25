(* BSIM7_132.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 132) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301625918603 ops=24826835 p=12 *)
Lemma bsim_132_00 : halts (TM_from_str "1RB0RA_1RC0LF_0RD0LD_1LE0RA_0RE1RF_1LB1RG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24826851). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=219535985789 ops=39186572 p=12 *)
Lemma bsim_132_01 : halts (TM_from_str "1RB1RC_0RC0RA_1LD0LF_1LE1RG_1LA0LB_---1LE_0LA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39186588). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=512634404252 ops=48110405 p=12 *)
Lemma bsim_132_02 : halts (TM_from_str "1RB0RA_0RC1LC_0LD0RA_1LE0RA_1RD0LF_0LG---_0LC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 48110421). vm_cast_no_check (eq_refl (Some true)). Qed.
