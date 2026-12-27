(* BSIM7_2075.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2075) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=86922269617858 ops=29682957 p=12 *)
Lemma bsim_2075_00 : halts (TM_from_str "1RB0LA_1RC1RE_1RD0RG_1LE0RE_1RF1LA_1LC1RF_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29682973). vm_cast_no_check (eq_refl (Some true)). Qed.
