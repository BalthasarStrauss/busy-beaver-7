(* BSIM7_17520.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17520) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18618501745837 ops=24716054 p=7 *)
Lemma bsim_17520_00 : halts (TM_from_str "1RB0LD_1RC0RG_1LD0LF_1RF1LE_1LC0LE_---0RB_1RA0LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 24716070). vm_cast_no_check (eq_refl (Some true)). Qed.
