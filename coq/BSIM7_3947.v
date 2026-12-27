(* BSIM7_3947.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3947) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82383770705818 ops=25753118 p=4 *)
Lemma bsim_3947_00 : halts (TM_from_str "1RB1LG_0LC1LA_1LE0RD_1RC1RF_1LF0LB_1RA0RF_---1RC") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 25753134). vm_cast_no_check (eq_refl (Some true)). Qed.
