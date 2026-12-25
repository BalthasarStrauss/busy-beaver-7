(* BSIM7_635.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 635) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31760812262 ops=21777820 p=6 *)
Lemma bsim_635_00 : halts (TM_from_str "1RB1RE_0LC0RB_0RA0LD_1LC0RE_1LD1LF_0LE1LG_1RB---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 21777836). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=85289356953 ops=21815942 p=12 *)
Lemma bsim_635_01 : halts (TM_from_str "1RB0RF_1LC1LF_0RG0LD_1RE1LD_0LE1RA_1LD0RC_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21815958). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=63992134184 ops=21817566 p=12 *)
Lemma bsim_635_02 : halts (TM_from_str "1RB1LA_1LC0RC_1LD1RD_1LF0RE_1LE0LA_---0LG_1RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21817582). vm_cast_no_check (eq_refl (Some true)). Qed.
