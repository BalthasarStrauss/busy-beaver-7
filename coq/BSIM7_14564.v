(* BSIM7_14564.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14564) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59103730763 ops=25403905 p=12 *)
Lemma bsim_14564_00 : halts (TM_from_str "1RB1LC_0LC0RF_0LE1RD_1RC1LF_1LA1LE_0RG0LA_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25403921). vm_cast_no_check (eq_refl (Some true)). Qed.
