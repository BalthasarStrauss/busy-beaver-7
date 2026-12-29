(* BSIM7_4650.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4650) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59813138382 ops=54199634 p=12 *)
Lemma bsim_4650_00 : halts (TM_from_str "1RB---_1RC0LF_1RD1LC_1LE0RF_0RA1LB_1LG1RF_1LD0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54199650). vm_cast_no_check (eq_refl (Some true)). Qed.
