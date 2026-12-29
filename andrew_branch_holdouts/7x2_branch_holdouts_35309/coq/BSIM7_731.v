(* BSIM7_731.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 731) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92342886803 ops=1507565 p=12 *)
Lemma bsim_731_00 : halts (TM_from_str "1RB1LE_0LC0RG_---0RD_1LE0LB_0LF0LD_1LA0RD_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92343527413 ops=1507565 p=12 *)
Lemma bsim_731_01 : halts (TM_from_str "1RB1LE_0LC0RG_---0RD_1LE0LB_0LF0LD_1LA1RB_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=92342406331 ops=1507565 p=12 *)
Lemma bsim_731_02 : halts (TM_from_str "1RB1LF_1LC0RE_---0LD_1LA0RG_1RB0RE_0LD0LG_1LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1507581). vm_cast_no_check (eq_refl (Some true)). Qed.
