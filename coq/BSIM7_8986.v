(* BSIM7_8986.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8986) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121474653899197 ops=41308922 p=6 *)
Lemma bsim_8986_00 : halts (TM_from_str "1RB---_0RC1RD_1LB1LA_1LE0RF_0LC0LF_0LG1RD_0RA0LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 41308938). vm_cast_no_check (eq_refl (Some true)). Qed.
