(* BSIM7_4653.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4653) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59813128193 ops=54199634 p=12 *)
Lemma bsim_4653_00 : halts (TM_from_str "1RB---_1RC1LF_1RD1LC_1LE0RG_1RA1LB_1LD0LC_1LF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54199650). vm_cast_no_check (eq_refl (Some true)). Qed.
