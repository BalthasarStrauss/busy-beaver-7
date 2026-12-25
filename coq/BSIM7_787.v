(* BSIM7_787.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 787) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429259224682 ops=43740786 p=12 *)
Lemma bsim_787_00 : halts (TM_from_str "1RB0RE_1LC1RG_1RE0LD_0RE1LF_1LC1RA_0LD0LF_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740802). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=101572000757817 ops=43740792 p=12 *)
Lemma bsim_787_01 : halts (TM_from_str "1RB0LD_0RC0LF_1LD1RG_1LE---_1LA0LB_0RD1RB_0RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=101571963198233 ops=43740792 p=12 *)
Lemma bsim_787_02 : halts (TM_from_str "1RB0LE_1LC0RA_1LD1LB_1RA0LG_1LC1RF_0RE0RF_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
