(* BSIM7_17201.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17201) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56101828773096 ops=24020305 p=12 *)
Lemma bsim_17201_00 : halts (TM_from_str "1RB1LC_1RC1LF_1LD0RG_0LD1LE_1LB1LA_0LC1RC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24020321). vm_cast_no_check (eq_refl (Some true)). Qed.
