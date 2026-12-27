(* BSIM7_2106.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2106) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150752008871521 ops=29905638 p=12 *)
Lemma bsim_2106_00 : halts (TM_from_str "1RB1RG_1RC0LB_0RD1RE_1LD1LB_1RA0RF_0RC0LF_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29905654). vm_cast_no_check (eq_refl (Some true)). Qed.
