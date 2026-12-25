(* BSIM7_005.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18241186858 ops=21622837 p=7 *)
Lemma bsim_005_00 : halts (TM_from_str "1RB---_1LC1RF_1RE0LD_0LC1RB_1RA1RB_1RB0RG_0RC1RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21622853). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=58080726326466 ops=21643618 p=12 *)
Lemma bsim_005_01 : halts (TM_from_str "1RB0RG_1RC0RE_1LD1RE_1LE0LD_1RF1RA_0RB1RF_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21643634). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=29165806214 ops=21942747 p=12 *)
Lemma bsim_005_02 : halts (TM_from_str "1RB0LE_0RC1RC_1RD1RG_1LA0LB_1RD1LF_1LB1LF_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21942763). vm_cast_no_check (eq_refl (Some true)). Qed.
