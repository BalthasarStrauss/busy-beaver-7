(* BSIM7_428.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 428) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51526217606 ops=806922 p=12 *)
Lemma bsim_428_00 : halts (TM_from_str "1RB0RD_1LC1RE_---0LD_1RA0LF_0RF0RG_1LD0LF_0RE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806938). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51527501636 ops=806930 p=12 *)
Lemma bsim_428_01 : halts (TM_from_str "1RB---_0LC0LG_1RD0RC_1LE0RC_1LF0LD_1RC1LB_0LB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806946). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=51527501636 ops=806930 p=12 *)
Lemma bsim_428_02 : halts (TM_from_str "1RB---_0LC0LG_1RD0RC_1LE0RC_1LF0LD_1RD1LB_0LB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 806946). vm_cast_no_check (eq_refl (Some true)). Qed.
