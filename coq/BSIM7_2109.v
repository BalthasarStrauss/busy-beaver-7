(* BSIM7_2109.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2109) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140079038638 ops=29940216 p=12 *)
Lemma bsim_2109_00 : halts (TM_from_str "1RB1LA_0RC0RD_1LD1RB_0LE1RF_1RA0LC_0LG1LE_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29940232). vm_cast_no_check (eq_refl (Some true)). Qed.
