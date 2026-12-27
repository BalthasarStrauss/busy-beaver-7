(* BSIM7_8088.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8088) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33385723800669 ops=34702772 p=12 *)
Lemma bsim_8088_00 : halts (TM_from_str "1RB1LB_1RC0LA_0LA1RD_1LA1RE_0RA1RF_1RG0RD_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34702788). vm_cast_no_check (eq_refl (Some true)). Qed.
